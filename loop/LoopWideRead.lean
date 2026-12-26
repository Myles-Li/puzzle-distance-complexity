-- 标记行的实际横步只要唯一，就可把半径扩大到二。向上越过一行的唯一可能偏移也将被排除。
import LoopCleanOptimal
namespace LoopLock.Normal
open Step
theorem cannot_fix {n r t c : Int} {a b : Word} {d : Bool}
    (hn : 2 ≤ n)
    (ha : quiet n r t a) (hb : quiet n r t b)
    (hz : vy n c (a++H r d :: b) = 0)
    (hk : cost n c (a++H r d :: b) ≤ 2*t+1) :
    ¬ same n (run n (r-vy n c a,c) (a++H r d :: b)) (r-vy n c a,c) := by
  have pre : run n (r-vy n c a,c) a = (r,c) := by
    have h : run n (r-vy n c a,c) a =
        (r-vy n c a+vy n c a,c) := by
      apply vertical_only ha
      intro l u hu
      have z : vy n c (l++u++H r d :: b) = 0 := by rw [←hu]; exact hz
      have k : cost n c (l++u++H r d :: b) ≤ 2*t+1 := by rw [←hu]; exact hk
      have e := interval z k
      rw [hu,vy_append]
      omega
    rw [h,show r-vy n c a+vy n c a=r by omega]
  have post : run n (r,c) b = (r-vy n c a,c) := by
    have h : run n (r,c) b = (r+vy n c b,c) := by
      apply vertical_only hb
      intro l u hu
      have e : a++[H r d]++l++u = a++H r d :: b := by
        rw [List.append_assoc,List.append_assoc,←hu]
        rfl
      have z : vy n c (a++[H r d]++l++u) = 0 := by rw [e]; exact hz
      have k : cost n c (a++[H r d]++l++u) ≤ 2*t+1 := by rw [e]; exact hk
      have q := interval z k
      omega
    rw [vy_append,vy] at hz
    change vy n c a+(0+vy n c b)=0 at hz
    rw [h,show r+vy n c b=r-vy n c a by omega]
  intro bad
  rw [run_append,pre,run] at bad
  have coll : same n (run n (act n (H r d) (r,c)) b) (run n (r,c) b) := by
    rw [post]
    exact bad
  have back := (run_rev coll).2
  simp only [act, if_pos rfl] at back
  have u : unit d = 1 ∨ unit d = -1 := by cases d <;> simp [unit]
  have contra := mod_small back (by omega) (by omega)
  change c+unit d=c at contra
  omega


theorem successor_only {n r s e x : Int} {m : Nat} (hn : 3*(m:Int)+1≤n)
    (hr : r ∈ marks 0 m) (hs : s ∈ marks 0 m) (bit : x=0 ∨ x=1)
    (lo : -2≤e) (hi : e≤2) (eq : (r-e)%n=(s-x)%n) :
    (r=s ∧ e=x) ∨ (s=r+3 ∧ x=1 ∧ e= -2) := by
  obtain ⟨i,_,l,v⟩ := marks_mem.mp hr
  obtain ⟨j,_,u,z⟩ := marks_mem.mp hs
  have := mod_small eq (by omega) (by omega)
  omega

theorem last_hit {xs : List Int} {p : Int → Prop} (e : ∃ i, i ∈ xs ∧ p i) :
    ∃ i, i ∈ xs ∧ p i ∧ ∀ j, j ∈ xs → p j → j≤i := by
  induction xs with
  | nil => simp at e
  | cons x xs ih =>
    by_cases a : ∃ i, i ∈ xs ∧ p i
    · obtain ⟨i,m,h,t⟩ := ih a
      by_cases b : p x ∧ i<x
      · refine ⟨x,List.mem_cons_self _ _,b.1,?_⟩
        intro j k y
        rcases List.mem_cons.mp k with q|q
        · omega
        · have := t _ q y; omega
      · refine ⟨i,List.mem_cons.mpr (Or.inr m),h,?_⟩
        intro j k y
        rcases List.mem_cons.mp k with q|q
        · subst j
          have : ¬ i<x := fun u => b ⟨y,u⟩
          omega
        · exact t _ q y
    · obtain ⟨i,m,h⟩ := e
      have k := (List.mem_cons.mp m).resolve_right (fun v => a ⟨_,v,h⟩)
      subst i
      refine ⟨x,List.mem_cons_self _ _,h,?_⟩
      intro j n y
      have := (List.mem_cons.mp n).resolve_right (fun v => a ⟨_,v,y⟩)
      omega

theorem prefix_compare {a b p q : Word} (e : a++b=p++q) :
    (∃ u, a=p++u) ∨ (∃ u, p=a++u) := by
  induction a generalizing p with
  | nil => exact Or.inr ⟨p,rfl⟩
  | cons x a ih =>
    cases p with
    | nil => exact Or.inl ⟨_,rfl⟩
    | cons y p =>
      rw [List.cons_append,List.cons_append] at e
      obtain ⟨r,h⟩ := List.cons.inj e
      subst y
      rcases ih h with ⟨u,k⟩|⟨u,k⟩
      · exact Or.inl ⟨u,by rw [List.cons_append,k]⟩
      · exact Or.inr ⟨u,by rw [List.cons_append,k]⟩

theorem two_apart {n c : Int} {a b p q : Word} (e : a++b=p++q)
    (net : vy n c (a++b)=0) (cheap : cost n c (a++b)≤4) :
    vy n c p - vy n c a ≤ 2 := by
  rcases prefix_compare e with ⟨u,k⟩|⟨u,k⟩
  · subst a
    have := interval (t:=2) net (by omega)
    rw [vy_append]
    omega
  · subst p
    rw [e] at net cheap
    have := interval (t:=2) net (by omega)
    rw [vy_append]
    omega

#print axioms cannot_fix
#print axioms successor_only
end LoopLock.Normal
