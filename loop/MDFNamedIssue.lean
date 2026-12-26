-- SPDX-License-Identifier: MIT
-- 总编译器只接受真假开关、任意整数名表和原始文字表。无效输入有明确定义的返回值。
import MDFNamedTable
namespace MDBudget.Named
open MDFlow MDJoin PriorityBoard
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000
variable (s : Form) (b : Bool)

-- 保持同一个多态执行入口，避免按每一种名称类型重新生成全部棋盘代码。
@[nospecialize,noinline] def emitGrid {I J : Type} [DecidableEq I] [DecidableEq J]
    (flag : Bool) (t : FromShort.Table I J) (h : FromShort.Valid t) :=
  FromShort.showGrid flag t h

theorem table_valid (h : Well s) : FromShort.Valid (table s h).val :=
  ⟨source s h,(table_ok s h).1⟩

def issue : Bill (Option Puzzle) :=
  let u := valid s
  if e : u.val=true then
    let h := (valid_ok s).1.mp e
    let t := table s h
    let z := emitGrid b t.val (table_valid s h)
    ⟨some z.val,u.time+t.time+z.time+2⟩
  else ⟨none,u.time+1⟩

theorem reject (h : ¬Well s) :
    (issue s b).val=none ∧ (issue s b).time≤budget s.names.length s.rows.length+1 := by
  have e := mt (valid_ok s).1.mp h
  simp only [issue,dif_neg e]
  exact ⟨trivial,Nat.succ_le_succ (valid_ok s).2⟩

def certified (h : Well s) :=
  emitGrid b (FromShort.encode (source s h)) (FromShort.valid _)

theorem show_eq {I J : Type} [DecidableEq I] [DecidableEq J]
    {t u : FromShort.Table I J} (h : FromShort.Valid t) (k : FromShort.Valid u)
    (e : t=u) : emitGrid b t h=emitGrid b u k := by
  subst u
  rfl

theorem accepted (h : Well s) :
    (issue s b).val=some (certified s b h).val ∧
    (issue s b).time=(valid s).time+(table s h).time+(certified s b h).time+2 := by
  have e := (valid_ok s).1.mpr h
  dsimp only [issue]
  rw [dif_pos e]
  dsimp only
  rw [show_eq b (table_valid s h) (FromShort.valid _) (table_ok s h).1]
  exact ⟨rfl,rfl⟩

theorem sideSize (h : Well s) :
    (certified s b h).val.n=FromShort.span b s.names.length s.rows.length := by
  have x : (source s h).atoms.seq.length=s.names.length := atom_count s h
  have y : (source s h).clauses.seq.length=s.rows.length := finite_size _
  rw [←x,←y]
  cases b
  · exact (FromShort.ordinary (source s h)).1
  exact (FromShort.alternate (source s h)).1

theorem prefixCost (v m : Nat) :
    budget v m+scanCost v m+2≤FromShort.span b v m*FromShort.span b v m := by
  have t : 100*(v+m+1)≤FromShort.span b v m := by
    cases b <;> simp [FromShort.span] <;> omega
  have k := Nat.mul_le_mul t t
  rw [MDGrid.four_mul] at k
  have h (a r : Nat) : v*(a*r)=a*(v*r) := Nat.mul_left_comm _ _ _
  have u := Nat.zero_le (v*m)
  have w := Nat.zero_le (v*v)
  have z := Nat.zero_le (m*m)
  simp only [budget,scanCost,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
    Nat.mul_assoc,h,Nat.mul_comm m v] at k ⊢
  omega

def charge (n : Nat) := 905*((n*n+1)*(n*n+1))+4*(n*n)
theorem timed (h : Well s) :
    (issue s b).time≤charge (certified s b h).val.n := by
  have p := prefixCost b s.names.length s.rows.length
  rw [←sideSize s b h] at p
  have q := FromShort.measured (source s h) b
  change (certified s b h).time≤ceiling (certified s b h).val.n at q
  have x := (valid_ok s).2
  have y := (table_ok s h).2
  rw [(accepted s b h).2]
  unfold charge
  unfold ceiling at q
  omega

#print axioms reject
#print axioms accepted
#print axioms timed
end MDBudget.Named
