#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""从源码在隔离临时目录重建 Lean 模块，检查指定定理及其公理依赖。"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
CHECK = ROOT / 'check'
DIRS = ('', 'formal', 'shared', 'slider', 'proof', 'certificate', 'diameter',
        'audit', 'models', 'landscape', 'sparse', 'reduction', 'loop')
PREFER = dict(Bank='certificate', Projection='models', Threshold='audit',
              Sweep='audit', Transport='diameter', GridTotal='slider', TinyRun='landscape')
TRUSTED = {'Classical.choice', 'Quot.sound', 'propext'}
WORDS = re.compile(r'\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|unsafe|unsafeCast|extern|implemented_by|opaque|run_tac|partial\s+def)\b')
AXIOM = re.compile(r"(?m)^'([^\r\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def source(name: str) -> Path:
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*', name):
        raise ValueError(f'非法模块名 {name!r}')
    if '.' in name:
        return ROOT.joinpath(*name.split('.')).with_suffix('.lean')
    paths = [ROOT / folder / (name + '.lean') for folder in DIRS]
    exists = [p for p in paths if p.is_file()]
    if len(exists) > 1 and name in PREFER:
        return ROOT / PREFER[name] / (name + '.lean')
    if len(exists) != 1:
        raise FileNotFoundError(f'模块 {name!r} 需要唯一来源，实际为 {exists}')
    return exists[0]


def code_only(s: str) -> str:
    # 去掉注释和字符串，避免把文献讨论中的关键字当成命令。
    i = level = 0
    chars = []
    while i < len(s):
        if s.startswith('/-', i):
            level += 1
            chars.append(' ')
            i += 2
        elif level and s.startswith('-/', i):
            level -= 1
            i += 2
        elif s[i] == '\n':
            chars.append('\n')
            i += 1
        elif level:
            i += 1
        elif s.startswith('--', i):
            i = s.find('\n', i)
            if i == -1:
                break
        elif s[i] == '"':
            i += 1
            while i < len(s) and s[i] != '"':
                i += 2 if s[i] == '\\' else 1
            i += 1
            chars.append(' ')
        else:
            chars.append(s[i])
            i += 1
    return ''.join(chars)


def gather(roots):
    deps, files, raw = {}, {}, {}

    def visit(module):
        if module == 'Init' or module in deps:
            return
        original = source(module)
        files[module] = original.relative_to(ROOT).as_posix()
        raw[module] = original.read_bytes()
        src = code_only(raw[module].decode('utf-8-sig'))
        keyword = WORDS.search(src)
        if keyword:
            raise ValueError(f'{original} 出现禁用项 {keyword[0]}')
        imported = [d for line in re.findall(r'^\s*import[ \t]+(.*)$', src, re.M)
                    for d in line.split() if d != 'Init']
        deps[module] = set(imported)
        for d in imported:
            visit(d)

    for m in roots:
        visit(m)
    return deps, files, raw


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_axioms(output: str, expect=()):
    result = {}
    for name, fields in AXIOM.findall(output):
        used = sorted(set(re.findall(r'[\w.]+', fields)))
        extra = set(used) - TRUSTED
        if extra:
            raise ValueError(f'核查 {name} 发现其他公理 {extra}')
        result[name] = used
    missing = set(expect) - result.keys()
    if missing:
        raise ValueError(f'缺少声明回执 {sorted(missing)}')
    return result


def all_roots(entries):
    # 三份轨迹导出程序均定义独立的 main。各自核验即可，避免把多个同名程序链接在一起。
    return sorted({item for s in entries for item in s['roots'] + s.get('standalone', [])})


def build(tmp: Path, lean: str, manifest, jobs: int):
    roots = sorted({item for s in manifest.values() for item in s['roots']})
    expect = sorted({item for s in manifest.values() for item in s['theorems']})
    deps, files, raw = gather(all_roots(manifest.values()))
    # 每个全新目录只拷入递归依赖的源，工作区中的 olean 或包缓存均不在搜索路径。
    result = dict(targets=list(manifest), modules={}, axioms={}, printed={})
    for name, content in sorted(raw.items()):
        rel = Path(*name.split('.')).with_suffix('.lean')
        p = tmp / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(content)
        result['modules'][name] = dict(path=files[name], sha256=digest(content),
                                       imports=sorted(deps[name]))
    entry = 'CheckHeadlines'
    commands = [f'import {m}' for m in roots]
    commands += [f'#print axioms {name}' for name in expect]
    (tmp / (entry + '.lean')).write_text('\n'.join(commands) + '\n', encoding='utf8')
    deps[entry] = set(roots)
    env = dict(os.environ, LEAN_PATH=str(tmp))
    env.pop('LEAN_SRC_PATH', None)

    def compile_one(name):
        path = Path(*name.split('.'))
        cmd = [lean, '-t0', '-j1', '--root=.', '-o', str(path.with_suffix('.olean')),
               str(path.with_suffix('.lean'))]
        call = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, encoding='utf8', errors='replace')
        output = call.stdout
        if call.returncode or any(w in output for w in ('sorryAx', "declaration uses 'sorry'")):
            raise RuntimeError(f'{name} 编译失败\n{output[:8000]}')
        report = check_axioms(output, expect if name == entry else ())
        # 公理输出必须逐条出现。单个文件可能重复请求同一项，故先比对输出条数，再按名称去重。
        if name != entry:
            n = len(re.findall(r'(?m)^\s*#print\s+axioms\s+', code_only(raw[name].decode('utf-8-sig'))))
            if len(AXIOM.findall(output)) != n:
                raise RuntimeError(f'{name} 公理输出条数不符，预期 {n}，实际 {len(AXIOM.findall(output))}\n'+output[:1000])
        warnings = [s for s in output.splitlines() if 'warning:' in s]
        return report, warnings

    done, running, pending = set(), {}, set(deps)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = sorted(k for k in pending if deps[k] <= done)
            for name in ready[:jobs-len(running)]:
                pending.remove(name)
                running[pool.submit(compile_one, name)] = name
            if not running:
                raise ValueError('依赖环 ' + str(sorted(pending)))
            for f in wait(running, return_when=FIRST_COMPLETED).done:
                name = running.pop(f)
                report, warnings = f.result()
                done.add(name)
                if name == entry:
                    result['axioms'] = report
                else:
                    result['modules'][name]['warnings'] = warnings
                    if report:
                        result['printed'][name] = report
                print(f'{len(done):3}/{len(deps)} {name}', flush=True)
                for note in warnings:
                    print(note, flush=True)
    # 耗时较长时避免把过程中变更的源码误记为通过。
    for k, blob in raw.items():
        if source(k).read_bytes() != blob:
            raise RuntimeError(f'{k} 在验证期间有修改，请重新核对')
    return result


def main():
    options = json.loads((CHECK / 'targets.json').read_text(encoding='utf-8-sig'))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('targets', nargs='*', metavar='NAME',
                        help=' '.join(options) + ' (默认为全部)')
    parser.add_argument('--lean', default=os.environ.get('LEAN', 'lean'))
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--report', type=Path)
    parser.add_argument('--list', action='store_true')
    args = parser.parse_args()
    selected = args.targets or list(options)
    if set(selected) - options.keys():
        parser.error('未知任务 ' + repr(set(selected) - options.keys()))
    manifest = {k: options[k] for k in selected}
    if args.list:
        deps, paths, _ = gather(all_roots(manifest.values()))
        for m in sorted(paths):
            print(f'{m:26} {paths[m]}')
        print(f'{len(deps)} modules')
        return
    lean = shutil.which(args.lean)
    if not lean:
        parser.error('请用 --lean 指定 Lean 4.8.0 可执行文件')
    lean = str(Path(lean).absolute())
    ver = subprocess.check_output([lean, '--version'], encoding='utf8').strip()
    print(ver, flush=True)
    if 'version 4.8.0,' not in ver:
        parser.error('本工程固定使用 Lean 4.8.0')
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='sliding-verify-') as tmp:
        result = build(Path(tmp), lean, manifest, args.jobs)
        # 总包复编时另由内核环境读出精确的声明显示类型，与交付的双语索引比对。
        if (ROOT/'STATEMENTS.md').is_file() and set(selected)==set(options):
            from signatures import verify
            verify(lean,Path(tmp),manifest,ROOT/'STATEMENTS.md')
    result.update(lean=ver, trust=0, threads_per_module=1)
    print(f"PASS {len(result['modules'])} modules, {len(result['axioms'])} theorems, "
          f"{time.monotonic()-start:.1f}s")
    local = {item for group in result['printed'].values() for item in group}
    print('Local and selected axiom checks / 去重后的公理核查',len(local.union(result['axioms'])))
    if args.report:
        args.report.write_text(json.dumps(result, indent=2, sort_keys=True,
                                           ensure_ascii=False) + '\n', encoding='utf8')


if __name__ == '__main__':
    main()
