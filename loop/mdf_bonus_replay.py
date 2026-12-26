# SPDX-License-Identifier: MIT
"""按实际移动规则核对指定的最短解和其余每条最短解。输出顺序由 Lean 的真假开关决定。"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
from mdf_priority_replay import PriorityInstance, require


class BonusInstance(PriorityInstance):
    def check_parameters(self):
        # 两个原输入分别为无变量的空公式和一个未用变量的空公式。
        self.title = ("空公式另附指定解", "一个未用变量另附指定解")[self.k]
        self.v = self.k+1
        require((self.m,self.r)==(self.k,self.v), "扩展公式的规模错误")
        require(self.T==6*self.v+2*self.m+1 and self.C==5*(2*self.v+self.m),
                "新增门数不符")
        require(self.n==3128*self.k+2435, "指定版本的边长不符")
        self.known = (1,)+(0,)*self.k
        self.expected = {self.known,(0,)} if self.k==0 else {self.known,(0,0),(0,1)}
        self.strict_words = set()
        self.assignments = set()

    def replay(self, guard, modes, trace):
        if not guard:
            bits = tuple(modes[1:2*self.v+1:2])
            require((bits==self.known)==(not self.assignments), "指定解必须先于其余严格解输出")
        return super().replay(guard,modes,trace)

    def check(self):
        table = super().check()
        table["given"] = table["strict"][0]
        table["remaining"] = len(self.strict_words)-1
        table["original"] = sorted(bits[1:] for bits in self.assignments if bits!=self.known)
        require(table["remaining"]==2**self.k,"其余最短解数量错误")
        return table


def replay(lean,tmp,env,cases,report):
    cmd = [lean,"-j","1","--run","MDFBonusRender.lean",*map(str,cases)]
    results = []
    with subprocess.Popen(cmd,cwd=tmp,env=env,stdout=subprocess.PIPE) as proc:
        try:
            for k in cases:
                result = BonusInstance(proc.stdout).check()
                require(result["case"]==k,"输出顺序错误")
                results.append(result)
                report(json.dumps(result,ensure_ascii=False,separators=(",",":")))
            require(not proc.stdout.read().strip() and proc.wait()==0,"导出异常")
        except BaseException:
            if proc.poll() is None:
                proc.terminate()
            raise
    return results


if __name__ == "__main__":
    script = Path(__file__).resolve().with_name("verify_mdf.py")
    raise SystemExit(subprocess.call([sys.executable,"-B","-X","utf8",str(script),
                                      "--bonus-replay",*sys.argv[1:]]))
