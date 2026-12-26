-- SPDX-License-Identifier: MIT
-- 记录模型下逐项核验：候选对、去空、目录写入、安装、逐线生成及输出。
import MDTableAudit
namespace MDGrid.Tables
open DirectedTRVB
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def candidates := (pair (pins N) (pair (pins N) tf)).seq.length

theorem trials : candidates N = 2*((pins N).seq.length*(pins N).seq.length) := by
  rw [candidates,pair_length,pair_length,Nat.mul_assoc]
  rfl

def events :=
  let m := (pins N).seq.length
  let w := width N
  let x := (crossings N).seq.length
  let g := gates N
  let l := (spec N).legs.length
  let z := (spec N).mounts.length
  -- 输入表复制、逐端口的顺序编号及扫描
  16*(g+m+1) + 16*(g+1)*m +
  -- 两种方向逐一判交，生成压缩后的记录并顺序追加
  32*candidates N + 16*x + 16*(m+1) +
  -- 单独分配整个槽数组，随后每一交点写入一次
  (4*(w*w) + 16*x + 5) +
  -- 原门的安装位置和交叉器的安装表
  (32*(g+1)*g + 16*z+16) +
  -- 逐条原线处理，给外层循环的读写另收费
  (mass (line_events N) (pins N).seq + 2*m+1) +
  -- 输出各表的头部、串接与长度字段
  24*(x+m+l+1) + 8*(m+1)

theorem workbound : events N ≤ (build N).time := by
  have g : gates N ≤ (pins N).seq.length := by rw [gates,pins_len]; omega
  have z : (spec N).mounts.length=gates N+(crossings N).seq.length := by
    rw [spec,List.length_map,nodes,MDFlow.union_size,MDFlow.union_size,gates,Nat.add_assoc]
  have l : (spec N).legs.length=(pins N).seq.length+2*(crossings N).seq.length := by
    rw [spec,List.length_map,departures_count]
  have e := mass.mono (f:=line_events N) (pins N).seq (line_cap N)
  rw [mass.const] at e
  have a := Nat.mul_le_mul_right (pins N).seq.length g
  have b := Nat.mul_le_mul g g
  have c := Nat.zero_le ((pins N).seq.length*(pins N).seq.length)
  dsimp only [events]
  rw [z,l,trials,exact_time,tally_formula]
  simp only [Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at e ⊢
  omega

theorem audited : (build N).val=spec N ∧ events N ≤ (build N).time ∧
    (build N).time≤5*((layout N).n*(layout N).n) :=
  ⟨(area N).1,workbound N,(area N).2⟩

end MDGrid.Tables
#print axioms MDGrid.Tables.audited
