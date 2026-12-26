-- SPDX-License-Identifier: MIT
import RootExtract

/-!
将所有只接一管或不接管的外分量分账。接触 Qᵢ 的整分量留给第 i 个端帽，
其余分量可用于开关错配。分配在计费前完成，因此两笔钱不会重叠。
-/
namespace Physical
open TileCharge

variable {d : RootPlan} {k : Nat} {β : Pos k} {B : Board k}
variable {s vis : List Cell} {a z : Zone} {zs os ss : Zones}
variable {i j : Bool} {vs : List Nat} {p q : Cell}

def flatCells : Zones → List Cell
  | [] => []
  | z::zs => z.sites ++ flatCells zs

theorem flat_length (zs : Zones) : (flatCells zs).length = money zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [flatCells,List.length_append,ih]
    rfl

theorem flat_spec (zs : Zones) (p : Cell) :
    p ∈ flatCells zs ↔ ∃ z, z ∈ zs ∧ p ∈ z.sites := by
  induction zs with
  | nil => simp [flatCells]
  | cons z zs ih =>
    rw [flatCells,append_mem,ih]
    constructor
    · rintro (hp | ⟨w,hw,hp⟩)
      · exact ⟨z,by simp,hp⟩
      exact ⟨w,by simp [hw],hp⟩
    rintro ⟨w,hw,hp⟩
    rcases List.mem_cons.mp hw with eq | tail
    · subst w
      exact .inl hp
    exact .inr ⟨w,tail,hp⟩

structure Accounts (d : RootPlan) (ss : Zones) (f : Bool → List Cell) (r : Zones) : Prop where
  cost : money ss = (f false).length + (f true).length + money r
  tip : ∀ i p, p ∈ f i ↔ ∃ z, z ∈ ss ∧ d.Q i ∈ z.arms ∧ p ∈ z.sites
  rest : ∀ z, z ∈ r ↔ z ∈ ss ∧ ∀ i, d.Q i ∉ z.arms

theorem split_by (ss : Zones) (P : Zone → Prop) :
    ∃ v w, (∀ z, z ∈ v ↔ z ∈ ss ∧ P z) ∧
      (∀ z, z ∈ w ↔ z ∈ ss ∧ ¬ P z) ∧ money ss = money v + money w := by
  obtain ⟨v,w,both,price,pv,qw⟩ := split_zones ss (P := P) (Q := fun z => ¬ P z)
    (fun z _ => Classical.em _)
  refine ⟨v,w,?_,?_,price⟩
  · intro z
    rw [both]
    exact ⟨fun e => ⟨.inl e,pv z e⟩,fun e => e.1.resolve_right (fun a => qw _ a e.2)⟩
  intro z
  rw [both]
  exact ⟨fun e => ⟨.inr e,qw z e⟩,fun e => e.1.resolve_left (fun a => e.2 (pv _ a))⟩

theorem Groups.allocate (g : Groups d s a zs os [] ss) (st : RootStatic d β B) :
    ∃ f r, Accounts d ss f r := by
  obtain ⟨v,w,first,second,price⟩ := split_by ss (fun z => d.Q false ∈ z.arms)
  obtain ⟨u,r,right,other,price'⟩ := split_by w (fun z => d.Q true ∈ z.arms)
  let f := fun i : Bool => if i then flatCells u else flatCells v
  refine ⟨f,r,?_,?_,?_⟩
  · simp [f,flat_length,price,price',Nat.add_assoc]
  · intro i p
    cases i with
    | false =>
      change p ∈ flatCells v ↔ _
      rw [flat_spec]
      constructor
      · rintro ⟨z,hz,hp⟩
        exact ⟨z,((first _).mp hz).1,((first _).mp hz).2,hp⟩
      rintro ⟨z,hz,hq,hp⟩
      exact ⟨z,(first _).mpr ⟨hz,hq⟩,hp⟩
    | true =>
      change p ∈ flatCells u ↔ _
      rw [flat_spec]
      constructor
      · rintro ⟨z,hz,hp⟩
        obtain ⟨hw,hq⟩ := (right _).mp hz
        exact ⟨z,((second _).mp hw).1,hq,hp⟩
      rintro ⟨z,hz,hq,hp⟩
      have no : d.Q false ∉ z.arms :=
        fun left => (st.different false).2.1 (arm_eq (g.small _ hz) left hq)
      exact ⟨z,(right _).mpr ⟨(second _).mpr ⟨hz,no⟩,hq⟩,hp⟩
  intro z
  rw [other,second]
  constructor
  · rintro ⟨⟨hz,l⟩,r⟩
    exact ⟨hz,fun i => by cases i <;> assumption⟩
  exact fun x => ⟨⟨x.1,x.2 false⟩,x.2 true⟩

variable {f : Bool → List Cell} {r : Zones}

theorem Groups.passive (g : Groups d s a zs os [] ss) (hz : z ∈ ss) : z ∈ zs :=
  (g.lists _).mpr (.inr (.inr hz))

theorem Groups.split (g : Groups d s a zs os [] ss) (hz : z ∈ a::zs) :
    z = a ∨ z ∈ os ∨ z ∈ ss := by
  rcases List.mem_cons.mp hz with eq | tail
  · exact .inl eq
  rcases (g.lists _).mp tail with live | absent | single
  · exact .inr (.inl live)
  · contradiction
  exact .inr (.inr single)

theorem Accounts.no_root (acc : Accounts d ss f r) (g : Groups d s a zs os [] ss) :
    corner0 ∉ f i := by
  intro hp
  obtain ⟨z,hz,_,inside⟩ := (acc.tip i corner0).mp hp
  exact g.away _ (g.passive hz) inside

theorem Accounts.sub (acc : Accounts d ss f r) (g : Groups d s a zs os [] ss)
    (hp : p ∈ f i) : p ∈ s := by
  obtain ⟨z,hz,_,inside⟩ := (acc.tip _ _).mp hp
  exact (g.div.cover p).mpr ⟨z,List.mem_cons.mpr (.inr (g.passive hz)),inside⟩

theorem Accounts.closed (acc : Accounts d ss f r) (g : Groups d s a zs os [] ss)
    (hp : p ∈ f i) (hq : q ∈ s) (e : Adj p q) : q ∈ f i := by
  obtain ⟨z,hz,hq',inside⟩ := (acc.tip _ _).mp hp
  have mem : z ∈ a::zs := List.mem_cons.mpr (.inr (g.passive hz))
  exact (acc.tip _ _).mpr ⟨z,hz,hq',g.div.closed z mem p inside q hq e⟩

theorem Accounts.only (acc : Accounts d ss f r) (g : Groups d s a zs os [] ss)
    (hp : p ∈ f i) {w : Nat} (hq : d.tube q = some w) (e : Adj p q) : w = d.Q i := by
  obtain ⟨z,hz,hq',inside⟩ := (acc.tip _ _).mp hp
  have mem : z ∈ a::zs := List.mem_cons.mpr (.inr (g.passive hz))
  exact arm_eq (g.small _ hz) ((g.div.arms z mem w).mpr ⟨p,inside,q,e,hq⟩) hq'

theorem Accounts.approach (acc : Accounts d ss f r) (g : Groups d s a zs os [] ss)
    (hp : p ∈ s) (hq : d.tube q = some (d.Q j)) (e : Adj p q)
    (no : ∀ z, z ∈ os → p ∈ z.sites → d.Q j ∈ z.arms → False) :
    p ∈ a.sites ∨ p ∈ f j := by
  obtain ⟨z,hz,inside⟩ := (g.div.cover p).mp hp
  have arm := (g.div.arms z hz _).mpr ⟨p,inside,q,e,hq⟩
  rcases g.split hz with eq | live | small
  · exact .inl (eq ▸ inside)
  · exact False.elim (no z live inside arm)
  exact .inr ((acc.tip _ _).mpr ⟨z,small,arm,inside⟩)

theorem Accounts.near_cap (acc : Accounts d ss f r) (g : Groups d s a zs os [] ss)
    (hp : p ∈ s) (hq : d.tube q = some (d.Q j)) (e : Adj p q)
    (corner : d.corner q = true) : p ∈ a.sites ∨ p ∈ f j := by
  apply acc.approach g hp hq e
  intro z hz mem _
  have ff : d.corner q = false := (g.main _ hz).far p mem q _ e hq
  rw [corner] at ff
  contradiction

theorem Accounts.first_side (acc : Accounts d ss f r) (g : Groups d s a zs os [] ss)
    (recov : Recovery d a os i vs)
    (hp : p ∈ s) (hq : d.tube q = some (d.Q i)) (e : Adj p q)
    (outside : p ∉ f i) : p ∈ a.sites :=
  (acc.approach g hp hq e (fun z hz _ => recov.absent z hz)).resolve_right outside

#print axioms Groups.allocate
#print axioms Accounts.near_cap
#print axioms Accounts.first_side

end Physical
