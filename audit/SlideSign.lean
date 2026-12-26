-- SPDX-License-Identifier: MIT
-- 有限支撑的标号置换。按给定格序依次消去首点，构造不依赖外部群库的符号。
import LocalTransport
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
namespace SlideCore.Finishing
open Lane
variable {B A : Board} {x y a b z : Cell} {n k : Nat} {L : List Cell}

def Inj (B : Board) : Prop := ∀ {x y}, B x=B y → x=y
def On (L : List Cell) (B : Board) : Prop := ∀ x, B x≠x → x∈L
def Closed (n : Nat) (B : Board) := ∀ x, B x≠x → inside n x

theorem exch_inj (a b : Cell) : Inj (exchange a b) := by
  intro x y h
  simpa only [exchange_twice] using congrArg (exchange a b) h
theorem Inj.swap (h : Inj B) (x y : Cell) : Inj (SlideCore.swap x y B) :=
  fun {_ _} e => exch_inj x y (h e)
theorem Inj.moved (h : Inj B) (e : B x≠x) : B (B x)≠B x := fun f => e (h f)
theorem Inj.image (h : Inj B) (c : Closed n B) (x : Cell) (hx : inside n x) : inside n (B x) := by
  by_cases e : B x=x
  · rw [e]; exact hx
  exact c _ (h.moved e)
theorem Closed.swap (c : Closed n B) (hx : inside n x) (hy : inside n y) :
    Closed n (SlideCore.swap x y B) := by
  intro z h
  by_cases a : z=x
  · subst z; exact hx
  by_cases b : z=y
  · subst z; exact hy
  rw [sw_away _ a b] at h
  exact c _ h

theorem reached (u : Run n A id a b k) : Inj A ∧ Closed n A ∧ A a=b := by
  generalize h : (id:Board)=D at u
  induction u with
  | @stop B _ _ _ =>
    subst B; exact ⟨fun {_ _} h => h,fun _ e => False.elim (e rfl),rfl⟩
  | @step B _ x y z _ hx hy _ _ ih =>
    obtain ⟨inj,cl,eq⟩ := ih h
    have i : Inj (swap x y (swap x y B)) := inj.swap x y
    have c := cl.swap hx hy
    rw [swap_twice] at i c
    rw [sw_right] at eq
    exact ⟨i,c,eq⟩

-- 在标签端交换，而非位置端交换。
def rename (a b : Cell) (B : Board) : Board := fun x => exchange a b (B x)
@[simp] theorem ex_l (a b : Cell) : exchange a b a=b := by simp [exchange]
@[simp] theorem ex_r (a b : Cell) : exchange a b b=a := by
  by_cases e : b=a <;> simp [exchange,e]
@[simp] theorem ex_d (a x : Cell) : exchange a a x=x := by
  by_cases e : x=a <;> simp [exchange,e]
@[simp] theorem rename_twice (a b : Cell) (B : Board) : rename a b (rename a b B)=B := by
  funext x; exact exchange_twice _ _ _
@[simp] theorem rename_self (a : Cell) (B : Board) : rename a a B=B := by
  funext x; exact ex_d _ _
theorem rename_comm (a b : Cell) (B : Board) : rename a b B=rename b a B := by
  funext x; exact exchange_symm _ _ _
theorem natural (h : Inj A) (a b x : Cell) :
    A (exchange a b x)=exchange (A a) (A b) (A x) := by
  by_cases xa : x=a
  · subst x; simp
  by_cases xb : x=b
  · subst x; simp
  rw [exch_away xa xb,exch_away (fun e => xa (h e)) (fun e => xb (h e))]
theorem sub (a b u v : Cell) (B : Board) :
    rename a b (rename u v B)=rename (exchange a b u) (exchange a b v) (rename a b B) := by
  funext x; exact natural (exch_inj a b) _ _ _
theorem at_input (h : Inj B) (x y : Cell) : swap x y B=rename (B x) (B y) B := by
  funext z; exact natural h _ _ _

def fix (x : Cell) (B : Board) : Board := rename x (B x) B
def sign : List Cell → Board → Bool
  | [],_ => false
  | x::xs,B => if B x=x then sign xs (fix x B) else !(sign xs (fix x B))
theorem fix_good (h : Inj B) (onL : On (x::L) B) : Inj (fix x B) ∧ On L (fix x B) := by
  refine ⟨fun {_ _} e => h (exch_inj x (B x) e),?_⟩
  intro y hy
  have e : y≠x := by intro a; subst y; simp [fix,rename] at hy
  have f : B y≠y := by
    intro g
    have z : y≠B x := fun eq => e (h (g.trans eq))
    exact hy (by simp [fix,rename,g,exch_away e z])
  exact (List.mem_cons.mp (onL y f)).resolve_left e

theorem rename_fix (B : Board) (xa : x≠a) (xb : x≠b) :
    fix x (rename a b B)=rename a b (fix x B) := by
  unfold fix
  rw [sub a b x (B x),exch_away xa xb]
  rfl

-- 交换标签 a,b 必翻转符号。消去的首点不在二者中时，直接传递原交换；
-- 若首点为 a，只有 B a 不等于 a,b 时才把交换改写为 B a 与 b 的交换。
theorem sign_flip (h : Inj B) (onL : On L B) (ha : a∈L) (hb : b∈L) (ab : a≠b) :
    sign L (rename a b B)=!(sign L B) := by
  induction L generalizing B a b with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hf,ofx⟩ := fix_good h onL
    have pivot (y : Cell) (hy : y∈x::xs) (xy : x≠y) :
        sign (x::xs) (rename x y B)=!(sign (x::xs) B) := by
      have my := (List.mem_cons.mp hy).resolve_left (Ne.symm xy)
      by_cases e : B x=x
      · have eq : rename x y B x=y := by simp [rename,e]
        rw [sign,sign,if_pos e,if_neg (by rw [eq]; exact Ne.symm xy)]
        unfold fix
        rw [eq,e,rename_twice,rename_self]
      by_cases f : B x=y
      · have eq : rename x y B x=x := by simp [rename,f]
        rw [sign,sign,if_neg e,if_pos eq]
        unfold fix
        rw [eq,f,rename_self,Bool.not_not]
      have eq : rename x y B x=B x := exch_away e f
      have ht := (List.mem_cons.mp (onL _ (h.moved e))).resolve_left e
      have inner : fix x (rename x y B)=rename (B x) y (fix x B) := by
        unfold fix
        rw [eq,sub x (B x) x y,ex_l,exch_away (Ne.symm xy) (Ne.symm f)]
      rw [sign,sign,if_neg e,if_neg (by rw [eq]; exact e),inner,ih hf ofx ht my f]
    by_cases xa : x=a
    · subst a; exact pivot b hb ab
    by_cases xb : x=b
    · subst b; rw [rename_comm]; exact pivot a ha (Ne.symm ab)
    have ma := (List.mem_cons.mp ha).resolve_left (Ne.symm xa)
    have mb := (List.mem_cons.mp hb).resolve_left (Ne.symm xb)
    have eq : rename a b B x=x ↔ B x=x := by
      have ex : exchange a b x=x := exch_away xa xb
      exact ⟨fun e => exch_inj a b (e.trans ex.symm),fun e => by simp [rename,e,ex]⟩
    rw [sign,sign,rename_fix B xa xb,ih hf ofx ma mb ab]
    by_cases e : B x=x
    · rw [if_pos e,if_pos (eq.mpr e)]
    rw [if_neg e,if_neg (fun f => e (eq.mp f))]

end SlideCore.Finishing
#print axioms SlideCore.Finishing.sign_flip
