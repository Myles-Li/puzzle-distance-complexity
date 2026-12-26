-- SPDX-License-Identifier: MIT
import Init
/-!
统一计量单位是处理一条固定形状的记录。
扫描表项、读写已编号的一个槽、更新一个坐标、生成一个固定长度的记录，
均只涉及常数个字操作。长表只传表头，实际遍历另行记账。
输入整数变量名按一次比较计一个记录，其位成本另计。
-/
namespace MDBudget

structure Bill (A : Type) where
  val : A
  time : Nat

namespace Bill
variable {A B : Type}

def one (x : A) : Bill A := ⟨x,1⟩

def bind (x : Bill A) (f : A → Bill B) : Bill B :=
  let y := f x.val
  ⟨y.val,x.time+y.time+1⟩

/-- 顺序映射。空表检查一次，每个输出槽收一次写入。 -/
def each (f : A → Bill B) : List A → Bill (List B)
  | [] => ⟨[],1⟩
  | a::l =>
    let h := f a
    let t := each f l
    ⟨h.val::t.val,h.time+t.time+1⟩

theorem each_val (f : A → Bill B) (l : List A) :
    (each f l).val=l.map (fun a => (f a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [each,List.map_cons]; exact congrArg (List.cons (f a).val) ih

theorem each_time (f : A → Bill B) (l : List A) (k : Nat)
    (cap : ∀ a,a∈l → (f a).time≤k) : (each f l).time≤(k+1)*l.length+1 := by
  induction l with
  | nil => simp [each]
  | cons a l ih =>
    have h := cap a (List.mem_cons_self _ _)
    have t := ih (fun x m => cap x (List.mem_cons_of_mem _ m))
    rw [each,List.length_cons,Nat.mul_succ]
    dsimp only
    omega

theorem each_uniform (f : A → Bill B) (l : List A) (k : Nat)
    (cap : ∀ a,a∈l → (f a).time=k) : (each f l).time=(k+1)*l.length+1 := by
  induction l with
  | nil => simp [each]
  | cons a l ih =>
    have h := cap a (List.mem_cons_self _ _)
    have t := ih (fun x m => cap x (List.mem_cons_of_mem _ m))
    rw [each,List.length_cons,Nat.mul_succ]
    dsimp only
    omega

end Bill
end MDBudget
