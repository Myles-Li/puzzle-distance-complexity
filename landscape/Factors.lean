/-
SPDX-License-Identifier: MIT
抽象换位串只用于描述最终置换。把涉及空格的换位消去，
再调用已经由逐格滑步证明的双换位，不能把抽象换位算成一步滑动。
-/
import WalkLink
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 1200000
variable {T : Type} {n k l : Nat} {a b c d z : Pos} {x : Box T} {F G : Pos → Pos}

inductive Word (n : Nat) : Nat → (Pos → Pos) → Prop where
  | nil : Word n 0 id
  | push {k : Nat} {f : Pos → Pos} {a b : Pos} (tail : Word n k f)
      (ha : InBoard n a) (hb : InBoard n b) (ne : a≠b) :
      Word n (k+1) (fun z => swap a b (f z))

inductive Away (n : Nat) (z : Pos) : Nat → (Pos → Pos) → Prop where
  | nil : Away n z 0 id
  | push {k : Nat} {f : Pos → Pos} {a b : Pos} (tail : Away n z k f)
      (ha : InBoard n a) (hb : InBoard n b) (ne : a≠b) (za : z≠a) (zb : z≠b) :
      Away n z (k+1) (fun t => swap a b (f t))

theorem Word.join (p : Word n k F) (q : Word n l G) :
    Word n (k+l) (fun z => G (F z)) := by
  induction q with
  | nil => exact p
  | push _ ha hb ne ih => exact ih.push ha hb ne

theorem Word.valid (p : Word n k F) (hz : InBoard n z) : InBoard n (F z) := by
  induction p with
  | nil => exact hz
  | push _ ha hb _ ih => exact swap_valid ha hb ih

theorem Away.fixed (p : Away n z k F) : F z=z := by
  induction p with
  | nil => rfl
  | push _ _ _ _ za zb ih => simp [swap,ih,za,zb]

theorem Away.execute (hn : 5≤n) (hx : Filled n x) (p : Away n x.2 k F) :
    (k%2=0 → Arrive n x (image F x)) ∧
    (k%2=1 → ∀ a b, InBoard n a → InBoard n b → a≠b → x.2≠a → x.2≠b →
      Arrive n x (image (fun z => swap a b (F z)) x)) := by
  induction p with
  | nil =>
    exact ⟨fun _ => arrive_refl hx,fun odd => by contradiction⟩
  | @push j f a b tail ha hb ab za zb ih =>
    constructor
    · intro even
      exact ih.2 (by omega) a b ha hb ab za zb
    · intro odd c d hc hd cd zc zd
      have init := ih.1 (by omega)
      have fz : (image f x).2=x.2 := tail.fixed
      exact init.join (pair_moves hn init.1 ha hb hc hd
        (by rw [fz]; exact za) (by rw [fz]; exact zb)
        (by rw [fz]; exact zc) (by rw [fz]; exact zd) ab cd)

theorem swap_inj {u v a b : Pos} : swap u v a = swap u v b ↔ a=b := by
  constructor
  · intro e
    have h := congrArg (swap u v) e
    rwa [swap_twice,swap_twice] at h
  · exact fun e => congrArg _ e

theorem swap_conjugate (u v a b z : Pos) :
    swap u v (swap a b z) = swap (swap u v a) (swap u v b) (swap u v z) := by
  by_cases x : z=a
  · subst z; simp [swap]
  by_cases y : z=b
  · subst z
    have ne : swap u v b≠swap u v a := fun e => x (swap_inj.mp e)
    rw [show swap a b b=a from by simp [swap,x]]
    change _ = (if swap u v b=swap u v a then _ else if swap u v b=swap u v b then _ else _)
    simp [ne]
  have xa : swap u v z≠swap u v a := fun e => x (swap_inj.mp e)
  have yb : swap u v z≠swap u v b := fun e => y (swap_inj.mp e)
  rw [show swap a b z=z from by simp [swap,x,y]]
  change _ = (if swap u v z=swap u v a then _ else if swap u v z=swap u v b then _ else _)
  rw [if_neg xa,if_neg yb]

theorem swap_same (z t : Pos) : swap z z t=t := by
  by_cases h : t=z <;> simp [swap,h]

def normal (z : Pos) (F : Pos → Pos) := fun t => swap z (F z) (F t)

def Reduced (n : Nat) (z : Pos) (k : Nat) (F : Pos → Pos) :=
  ∃ j, Away n z j (normal z F) ∧ (j+(if F z=z then 0 else 1))%2=k%2

-- 新换位以 z 为一个端点。若当前 F z 也是端点，归一化后的换位串无需增加。
theorem reduce_pivot (w : Word n k F) (hz : InBoard n z)
    (ha : InBoard n a) (ne : z≠a) (pr : Reduced n z k F) :
    Reduced n z (k+1) (fun v => swap z a (F v)) := by
  obtain ⟨j,away,odd⟩ := pr
  have hz' := w.valid hz
  by_cases same : F z=z
  · have eq : normal z (fun v => swap z a (F v))=normal z F := by
      funext v
      simp only [normal,same,show swap z a z=a by simp [swap],swap_twice,swap_same]
    refine ⟨j,by rw [eq]; exact away,?_⟩
    simp [same,swap,Ne.symm ne] at odd ⊢; omega
  by_cases hit : F z=a
  · have eq : normal z (fun v => swap z a (F v))=normal z F := by
      funext v
      simp only [normal,hit,show swap z a a=z by simp [swap,Ne.symm ne],swap_same]
    refine ⟨j,by rw [eq]; exact away,?_⟩
    simp [hit,swap,Ne.symm ne] at odd ⊢; omega
  have fix : swap z a (F z)=F z := by simp [swap,same,hit]
  have eq : normal z (fun v => swap z a (F v)) =
      fun v => swap (F z) a (normal z F v) := by
    funext v
    simp only [normal,fix,swap_conjugate z (F z) z a,
      show swap z (F z) z=F z by simp [swap],
      show swap z (F z) a=a by simp [swap,Ne.symm ne,Ne.symm hit]]
  refine ⟨j+1,by rw [eq]; exact away.push hz' ha hit (Ne.symm same) ne,?_⟩
  simp [fix,same] at odd ⊢; omega


theorem reduce_word (w : Word n k F) (hz : InBoard n z) : Reduced n z k F := by
  induction w with
  | nil =>
    refine ⟨0,?_,by simp⟩
    have eq : normal z id=id := by funext u; simp [normal,swap_same]
    rw [eq]
    exact .nil
  | @push m f u v tail hu hv ne ih =>
    by_cases x : z=u
    · subst u
      exact reduce_pivot tail hz hv ne ih
    by_cases y : z=v
    · subst v
      have e : (fun s => swap u z (f s))=(fun s => swap z u (f s)) :=
        funext (fun s => swap_comm _ _ _)
      rw [e]
      exact reduce_pivot tail hz hu (Ne.symm ne) ih
    obtain ⟨j,p,odd⟩ := ih
    have fixed : swap u v z=z := by simp [swap,x,y]
    have iff : swap u v (f z)=z ↔ f z=z :=
      (show swap u v (f z)=z ↔ swap u v (f z)=swap u v z by rw [fixed]).trans swap_inj
    have eq : normal z (fun s => swap u v (f s)) =
        fun s => swap u v (normal z f s) := by
      funext s
      simp only [normal,swap_conjugate u v z (f z),fixed]
    refine ⟨j+1,by rw [eq]; exact p.push hu hv ne x y,?_⟩
    simp only [iff]
    omega

theorem even_loop (hn : 5≤n) (hx : Filled n x) (w : Word n k F)
    (even : k%2=0) (fixed : F x.2=x.2) :
    Arrive n x (image F x) := by
  obtain ⟨j,p,e⟩ := reduce_word w hx.1.blank
  have eq : normal x.2 F=F := by
    funext s
    simp only [normal,fixed,swap_same]
  rw [eq] at p
  simp [fixed,even] at e
  exact (p.execute hn hx).1 e

-- 允许在盘外任意延拓。仅盘内等式参与几何合成。
def Even (n : Nat) (F : Pos → Pos) :=
  ∃ k G, Word n k G ∧ k%2=0 ∧ ∀ z, InBoard n z → G z=F z

theorem even_id (n : Nat) : Even n id := ⟨0,id,.nil,rfl,fun _ _ => rfl⟩

theorem Even.congr (w : Even n F) (eq : ∀ t, InBoard n t → F t=G t) : Even n G := by
  obtain ⟨j,f,p,odd,h⟩ := w
  exact ⟨j,f,p,odd,fun t ht => (h t ht).trans (eq t ht)⟩

theorem Even.join (p : Even n F) (q : Even n G) : Even n (fun z => G (F z)) := by
  obtain ⟨k,f,w,e,h⟩ := p
  obtain ⟨l,g,u,d,r⟩ := q
  refine ⟨k+l,_,w.join u,by omega,?_⟩
  intro z hz
  rw [r _ (w.valid hz),h z hz]

theorem Even.execute (p : Even n F) (hn : 5≤n) (hx : Filled n x) (fixed : F x.2=x.2) :
    Arrive n x (image F x) := by
  obtain ⟨j,f,w,e,h⟩ := p
  have eq : image f x=image F x := Prod.ext
    (funext (fun i => h _ (hx.1.labeled i))) (h _ hx.1.blank)
  rw [←eq]
  exact even_loop hn hx w e ((h _ hx.1.blank).trans fixed)

#print axioms reduce_word
#print axioms Even.execute
end OptimalSearch.Sliding.Hard
