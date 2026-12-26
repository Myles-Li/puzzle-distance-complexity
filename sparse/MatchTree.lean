-- 多层配平的有限置换算法骨架。以总失配层数和受保护项失配数为整数势能。
import models.GridPrefix
namespace MultiMatch
open SharedLine Freight
variable {M k i j x y t u v : Nat} {f g : Nat → Nat}

structure Perm (M : Nat) where
  get : Nat → Nat
  valid : ∀ i, i<M → get i<M
  sep : Sep M get
  full : ∀ i, i<M → Covers M get i
instance : CoeFun (Perm M) (fun _ => Nat → Nat) := ⟨Perm.get⟩

def identity (M : Nat) : Perm M :=
  ⟨id,fun _ h => h,fun _ _ _ _ e => e,fun i hi => ⟨i,hi,rfl⟩⟩

def swap (x y t : Nat) := if t=x then y else if t=y then x else t
@[simp] theorem swap_x (x y : Nat) : swap x y x=y := by simp [swap]
@[simp] theorem swap_y (x y : Nat) : swap x y y=x := by
  by_cases e : y=x <;> simp [swap,e]
theorem swap_other (ux : u≠x) (uy : u≠y) : swap x y u=u := by simp [swap,ux,uy]
theorem invol (x y u : Nat) : swap x y (swap x y u)=u := by
  by_cases ux : u=x
  · subst u;simp
  by_cases uy : u=y
  · subst u;simp
  rw [swap_other ux uy,swap_other ux uy]

theorem swap_in (hx : x<M) (hy : y<M) (hu : u<M) : swap x y u<M := by
  unfold swap;split <;> first | assumption | split <;> assumption

def switched (a : Perm M) (hx : x<M) (hy : y<M) : Perm M where
  get := fun u => a (swap x y u)
  valid := fun _ hu => a.valid _ (swap_in hx hy hu)
  sep := by
    intro u v hu hv hit
    have eq := a.sep _ _ (swap_in hx hy hu) (swap_in hx hy hv) hit
    simpa only [invol] using congrArg (swap x y) eq
  full := by
    intro u hu
    obtain ⟨v,hv,eq⟩ := a.full _ hu
    exact ⟨_,swap_in hx hy hv,by simp only [invol,eq]⟩

theorem Perm.total_eq (a : Perm M) (w : Nat → Nat) :
    total M (fun i => w (a i))=total M w :=
  Nat.le_antisymm (inc_total a.sep (M:=M) (g:=id) (fun _ hi => ⟨_,a.valid _ hi,rfl⟩) w)
    (inc_total (f:=id) (N:=M) (fun _ _ _ _ e => e) a.full w)

theorem two_places (hx : x<M) (hy : y<M) (ne : x≠y)
    (off : ∀ u, u<M → u≠x → u≠y → f u=g u) :
    total M f + g x + g y = total M g + f x + f y := by
  have see (r j : Nat) (h : j<M) : total M (fun i => r*(if i=j then 1 else 0))=r := by
    rw [total_mul,one_cell,if_pos h,Nat.mul_one]
  have eq := total_change M (f:=fun i => f i+g x*(if i=x then 1 else 0)+g y*(if i=y then 1 else 0))
    (g:=fun i => g i+f x*(if i=x then 1 else 0)+f y*(if i=y then 1 else 0)) (by
      intro i hi
      by_cases ix : i=x
      · subst i;simp [ne,Nat.add_comm]
      by_cases iy : i=y
      · subst i;simp [ix,Nat.add_comm]
      simp [ix,iy,off _ hi ix iy])
  rw [total_add,total_add,total_add,total_add,see _ _ hx,see _ _ hx,see _ _ hy,see _ _ hy] at eq
  exact eq

structure Tree (M k : Nat) where
  label : Nat → Nat → Nat
  seat : Nat → Nat → Nat
  pin : Nat → Bool
  nested : ∀ i j, i≤j → j≤k → ∀ x y, x<M → y<M →
    label j x=seat j y → label i x=seat i y

def miss (t : Tree M k) (a : Perm M) (i x : Nat) :=
  if t.label i x=t.seat i (a x) then 0 else 1

def bonus (t : Tree M k) (a : Perm M) (x : Nat) :=
  if t.pin x=true then miss t a k x else 0

def loss (t : Tree M k) (a : Perm M) (x : Nat) :=
  total (k+1) (fun i => miss t a i x) + bonus t a x

structure Best (t : Tree M k) (a : Perm M) : Prop where
  low : ∀ r : Perm M, total M (loss t a) ≤ total M (loss t r)

theorem exists_best (t : Tree M k) : ∃ a, Best t a := by
  obtain ⟨a,_,g⟩ := minimum (fun a : Perm M => total M (loss t a))
    (show ∃ _ : Perm M, True from ⟨identity M,trivial⟩)
  exact ⟨a,⟨fun r => g r trivial⟩⟩

variable {a : Perm M} {T : Tree M k}

theorem Best.switch (w : Best T a) (hx : x<M) (hy : y<M) (ne : x≠y) :
    loss T a x + loss T a y ≤
      loss T (switched a hx hy) x + loss T (switched a hx hy) y := by
  have p := w.low (switched a hx hy)
  have e := two_places (f:=loss T a) (g:=loss T (switched a hx hy)) hx hy ne
    (by
      intro u _ ux uy
      simp [loss,miss,bonus,switched,swap_other ux uy])
  omega

theorem leaves (t : Tree M k) (a : Perm M) (hx : x<M) (hy : y<M)
    (xy : t.label i x = t.seat i (a y)) :
    miss t (switched a hx hy) i x=0 := by simp [miss,switched,xy]

theorem above (jk : j≤k) (ij : i≤j) (hx : x<M) (hy : y<M)
    (xy : T.label j x=T.seat j (a y)) :
    miss T (switched a hx hy) i x + miss T (switched a hx hy) i y ≤
      miss T a i x + miss T a i y := by
  have hit := T.nested i j ij jk x _ hx (a.valid y hy) xy
  rw [leaves T a hx hy hit]
  simp only [miss,switched,swap_y]
  by_cases p : T.label i x=T.seat i (a x)
  · by_cases q : T.label i y=T.seat i (a y)
    · rw [if_pos (q.trans (hit.symm.trans p))];omega
    rw [if_neg q];split <;>omega
  rw [if_neg p]
  split <;> split <;>omega

theorem below (_jk : j≤k) (ji : j≤i) (ik : i≤k) (hx : x<M)
    (xx : T.label j x≠T.seat j (a x)) :
    miss T a i x=1 := by
  unfold miss
  rw [if_neg (fun h => xx (T.nested j i ji ik x _ hx (a.valid _ hx) h))]

#print axioms exists_best
#print axioms Best.switch
end MultiMatch
