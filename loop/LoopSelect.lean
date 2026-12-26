-- 从副本中挑行。不可读顶点必须把其所有副本计入受污染行预算。
import LoopRows
namespace LoopLock

theorem Order.front {v : Int} {vs xs : List Int} (ord : Order vs xs)
    (ne : v ∉ vs) : Order (v::vs) (v::xs) := by
  refine ⟨⟨fun h => ne ((ord.members v).mp h),ord.diff⟩,?_⟩
  intro i
  rw [List.mem_cons,List.mem_cons,ord.members]

theorem Order.middle {v : Int} {vs a b : List Int} (ord : Order vs (a++b))
    (ne : v ∉ vs) : Order (v::vs) (a++v::b) := by
  have d := distinct_cat.mp ord.diff
  have sep : v ∉ a++b := fun h => ne ((ord.members v).mp h)
  refine ⟨distinct_cat.mpr ⟨d.1,⟨?_,d.2.1⟩,?_⟩,?_⟩
  · exact fun h => sep (mem_cat.mpr (Or.inr h))
  · intro i hi m
    rcases List.mem_cons.mp m with e|h
    · subst i; exact sep (mem_cat.mpr (Or.inl hi))
    · exact d.2.2 _ hi h
  · intro i
    rw [mem_cat,List.mem_cons,List.mem_cons,←ord.members,mem_cat,or_left_comm]

structure Picks (cap : Nat) (own : Int → Int) (good : Int → Prop)
    (vs rows chosen extra bad : List Int) : Prop where
  free : ∀ r, r ∈ chosen → r ∈ rows ∧ good r
  omitted : ∀ r, r ∈ extra → r ∈ rows
  charged : ∀ r, r ∈ bad → r ∈ rows ∧ ¬good r
  diff : distinct bad
  count : bad.length=extra.length*cap
  order : Order vs (chosen.map own ++ extra.map own)

theorem chooseRows {cap : Nat} {own : Int → Int} {vs rows : List Int}
    (b : Bundle cap own vs rows) (pos : 0 < cap)
    (dp : distinct vs) (dr : distinct rows) (good : Int → Prop) :
    ∃ chosen extra bad, Picks cap own good vs rows chosen extra bad := by
  induction b with
  | nil =>
    refine ⟨[],[],[],by simp,by simp,by simp,True.intro,by simp,True.intro,?_⟩
    intro i; simp
  | @cons v vs chunk tail len fix _ ih =>
    have splitd := distinct_cat.mp dr
    obtain ⟨c,e,b,h⟩ := ih dp.2 splitd.2.1
    have into : ∀ r, r ∈ tail → r ∈ chunk++tail :=
      fun _ hr => mem_cat.mpr (Or.inr hr)
    by_cases first : ∃ r, r ∈ chunk ∧ good r
    · obtain ⟨r,hr,hg⟩ := first
      refine ⟨r::c,e,b,?_,fun i m => into _ (h.omitted i m),?_,h.diff,h.count,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with eq|hc
        · subst i; exact ⟨mem_cat.mpr (Or.inl hr),hg⟩
        · exact ⟨into _ (h.free _ hc).1,(h.free _ hc).2⟩
      · intro i hi
        exact ⟨into _ (h.charged _ hi).1,(h.charged _ hi).2⟩
      · rw [List.map_cons,fix _ hr,List.cons_append]
        exact h.order.front dp.1
    · have exists_r : ∃ r, r ∈ chunk := by
        cases chunk with
        | nil => simp at len; omega
        | cons r xs => exact ⟨r,List.mem_cons_self _ _⟩
      obtain ⟨r,hr⟩ := exists_r
      refine ⟨c,r::e,chunk++b,?_,?_,?_,?_,?_,?_⟩
      · intro i hi
        exact ⟨into _ (h.free _ hi).1,(h.free _ hi).2⟩
      · intro i hi
        rcases List.mem_cons.mp hi with eq|hc
        · subst i; exact mem_cat.mpr (Or.inl hr)
        · exact into _ (h.omitted _ hc)
      · intro i hi
        rcases mem_cat.mp hi with hc|hb
        · exact ⟨mem_cat.mpr (Or.inl hc),fun hg => first ⟨_,hc,hg⟩⟩
        · exact ⟨into _ (h.charged _ hb).1,(h.charged _ hb).2⟩
      · exact distinct_cat.mpr ⟨splitd.1,h.diff,
          fun i hi hm => splitd.2.2 i hi (h.charged _ hm).1⟩
      · rw [List.length_append,len,h.count,List.length_cons,Nat.succ_mul,Nat.add_comm]
      · rw [List.map_cons,fix _ hr]
        exact h.order.middle dp.1

theorem Picks.rescan {cap : Nat} {own : Int → Int} {good : Int → Prop}
    {vs rows chosen extra bad found : List Int}
    (h : Picks cap own good vs rows chosen extra bad)
    (d : distinct found) (eq : ∀ r, r ∈ found ↔ r ∈ chosen) :
    Order vs ((found++extra).map own) := by
  rw [List.map_append]
  have u := distinct_cat.mp h.order.diff
  have mem := map_equiv (f:=own) eq
  refine ⟨distinct_cat.mpr ⟨?_,u.2.1,?_⟩,?_⟩
  · exact distinct_map d (fun i j hi hj =>
      map_inj u.1 i j ((eq _).mp hi) ((eq _).mp hj))
  · exact fun i hi => u.2.2 _ ((mem _).mp hi)
  · intro i
    rw [mem_cat,mem,←mem_cat,h.order.members]

theorem mass_isum (f : Int → Int) (xs : List Int) :
    mass f xs=isum (fun i => norm (f i)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mass,isum,ih]

theorem Picks.selection {n t : Int} {cap : Nat} {own : Int → Int} {w : Word}
    {vs rows chosen extra bad : List Int} {es : List Slot}
    (h : Picks cap own (fun r => clean n r t w) vs rows chosen extra bad)
    (g : Graph vs es cap) (ge : ((slots vs es cap).length : Int) ≤ n) :
    Selection n t rows (fun r => vec n (slots vs es cap) (own r)) w chosen extra bad := by
  have d := distinct_cat.mp h.order.diff
  refine ⟨h.free,fun c _ _ => vec_mass _ _ d.1 c,fun r hr => (h.charged r hr).2,
      fun r hr => (h.charged r hr).1,h.diff,?_⟩
  simp only [mass_isum]
  rw [total_isum]
  have e : isum (fun x => weight n (vec n (slots vs es cap) (own x))) extra =
           isum (fun _ => (cap : Int)) extra := by
    apply isum_ext
    intro i hi
    have m : own i ∈ vs := (h.order.members _).mp (mem_cat.mpr
      (Or.inr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
    exact (vec_weight ge (own i)).trans (slots_degree g m)
  unfold weight at e
  rw [e,isum_const,h.count,Int.ofNat_mul]
  exact Int.le_refl _

#print axioms chooseRows
#print axioms Picks.selection
#print axioms Picks.rescan
end LoopLock
