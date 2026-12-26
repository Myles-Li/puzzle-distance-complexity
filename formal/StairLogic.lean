-- SPDX-License-Identifier: MIT
-- 两个公式分别用偶数和奇数变量名，保留整数变量名及空子句。
import MDFInput
namespace MDFlow.Input.Pair
variable {f g : Raw}

def tag (b : Int) (l : Lit) : Lit := (2*l.1+b,l.2)
def mark (b : Int) (f : Raw) : Raw := f.map (fun c => c.map (tag b))
def both (f g : Raw) : Raw := mark 0 f ++ mark 1 g

def holds (v : Int → Bool) (f : Raw) :=
  ∀ c,c∈f → ∃ l, l∈c ∧ v l.1=l.2

theorem pull (b : Int) (v : Int → Bool) :
    holds v (mark b f) ↔ holds (fun x => v (2*x+b)) f := by
  constructor
  · intro h c m
    obtain ⟨l,u,t⟩ := h _ (List.mem_map.mpr ⟨c,m,rfl⟩)
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp u
    exact ⟨a,ma,t⟩
  intro h c m
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,u,t⟩ := h _ md
  exact ⟨tag b l,List.mem_map.mpr ⟨l,u,rfl⟩,t⟩

theorem cat {c : Clause} : c∈f++g ↔ c∈f ∨ c∈g := by
  induction f with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem both_sat : Sat (both f g) ↔ Sat f ∧ Sat g := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨⟨fun x => v (2*x+0),(pull (f:=f) 0 v).mp (fun c m => h c (cat.mpr (.inl m)))⟩,
      ⟨fun x => v (2*x+1),(pull (f:=g) 1 v).mp (fun c m => h c (cat.mpr (.inr m)))⟩⟩
  rintro ⟨⟨v,p⟩,⟨u,q⟩⟩
  let w := fun x : Int => if x%2=0 then v (x/2) else u (x/2)
  have a : (fun x => w (2*x+0))=v := by
    funext x; dsimp only [w]
    rw [if_pos (by omega),show (2*x+0)/2=x by omega]
  have b : (fun x => w (2*x+1))=u := by
    funext x; dsimp only [w]
    rw [if_neg (by omega),show (2*x+1)/2=x by omega]
  refine ⟨w,?_⟩
  intro c m
  rcases cat.mp m with l|r
  · exact (pull 0 w).mpr (a.symm ▸ (show holds v f from p)) c l
  exact (pull 1 w).mpr (b.symm ▸ (show holds u g from q)) c r

theorem mark_three (b : Int) (h : Three f) : Three (mark b f) := by
  intro c m
  obtain ⟨d,a,rfl⟩ := List.mem_map.mp m
  rw [List.length_map]
  exact h d a

theorem both_three (p : Three f) (q : Three g) : Three (both f g) :=
  fun c m => (cat.mp m).elim (mark_three _ p c) (mark_three _ q c)

theorem both_len (f g) : (both f g).length=f.length+g.length := by
  simp [both,mark]

theorem no_sat : ¬Sat [[]] := by
  rintro ⟨v,h⟩
  obtain ⟨l,m,_⟩ := h [] (by simp)
  contradiction
end MDFlow.Input.Pair
#print axioms MDFlow.Input.Pair.both_sat

