-- SPDX-License-Identifier: MIT
-- 查询一条全局边。使用商余唯一解码，只检查当前片的局部边及十六个端口。
import TileKit
namespace Tiles
open TileCharge Coarse
variable {b p x y : Cell}

def blockOf (x : Cell) : Cell := (x.1/65,x.2/65)
def offsetOf (x : Cell) : Cell := (x.1%65,x.2%65)

theorem unpack (x : Cell) : origin (blockOf x) (offsetOf x)=x := by
  apply Prod.ext <;> simp only [origin,blockOf,offsetOf] <;> omega

theorem decode (lp : Local p) (b : Cell) :
    blockOf (origin b p)=b ∧ offsetOf (origin b p)=p := by
  unfold Local at lp
  constructor <;> apply Prod.ext <;> simp only [origin,blockOf,offsetOf] <;> omega

def sidePorts (t h : Bool) : List Port :=
  [⟨t,h,0⟩,⟨t,h,1⟩,⟨t,h,2⟩,⟨t,h,3⟩]
def ports := sidePorts false false ++ sidePorts false true ++
  sidePorts true false ++ sidePorts true true

theorem all_ports (u : Port) : u ∈ ports := by
  rcases u with ⟨a,h,i⟩
  have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have size := i.isLt
    have d : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    exact d.imp (@Fin.ext 4 i 0) (fun e => e.imp (@Fin.ext 4 i 1)
      (fun f => f.imp (@Fin.ext 4 i 2) (@Fin.ext 4 i 3)))
  cases a <;> cases h <;> rcases choices with rfl|rfl|rfl|rfl <;> decide

namespace Map
abbrev Reader := Cell → Cell → Cell → Nat → Bool

def Reads (a : Map) (read : Reader) :=
  ∀ b p q j, read b p q j=true ↔ ∃ i, a.Touch b i p q ∧ a.label b i=j

def via (a : Map) (b p y : Cell) (j : Nat) (u : Port) : Bool :=
  decide (p=u.foot) && decide (y=origin (u.neighbor b) u.flip.foot) &&
    match a.lead b u with
    | none => false
    | some i => decide (a.label b i=j)

def test (a : Map) (read : Reader) (x y : Cell) (j : Nat) :=
  (decide (blockOf x=blockOf y) &&
    read (blockOf x) (offsetOf x) (offsetOf y) j) ||
  ports.any (a.via (blockOf x) (offsetOf x) y j)

def query (a : Map) (read : Reader) (P : Nat) (x y : Cell) (j : Nat) :=
  a.test read x y j ||
    decide ((x=source ∧ y=elbow ∧ j=P) ∨ (y=source ∧ x=elbow ∧ j=P))

variable {a : Map} {m : Int} {P j : Nat} {Q : Bool → Nat} {read : Reader}

theorem via_ok {u : Port} : a.via b p y j u=true ↔
    ∃ i, a.lead b u=some i ∧ p=u.foot ∧ y=origin (u.neighbor b) u.flip.foot ∧ a.label b i=j := by
  unfold via
  cases a.lead b u with
  | none => simp
  | some i =>
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · exact fun t => ⟨i,rfl,t.1.1,t.1.2,t.2⟩
    rintro ⟨k,e,p,q,t⟩
    have eq := Option.some.inj e
    subst k
    exact ⟨⟨p,q⟩,t⟩

theorem test_ok (h : a.Verified m P Q) (rd : a.Reads read) :
    a.test read x y j=true ↔ a.Plain x y j := by
  unfold test
  rw [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,rd,List.any_eq_true]
  constructor
  · rintro (⟨same,i,t,name⟩|⟨u,_,v⟩)
    · exact ⟨blockOf x,i,offsetOf x,Or.inl ⟨offsetOf y,t,by rw [same,unpack]⟩,
        (unpack _).symm,name⟩
    obtain ⟨i,e,p,q,name⟩ := via_ok.mp v
    exact ⟨blockOf x,i,offsetOf x,Or.inr ⟨u,e,p,q⟩,(unpack _).symm,name⟩
  rintro ⟨b,i,p,t,rfl,name⟩
  obtain ⟨xblock,xoff⟩ := decode (h.limits t).2 b
  rw [xblock,xoff]
  rcases t with ⟨q,u,rfl⟩|⟨port,e,f,g⟩
  · obtain ⟨yblock,yoff⟩ := decode (h.shape _ _ _ _ u.symm).2.1 b
    rw [yblock,yoff]
    exact Or.inl ⟨rfl,i,u,name⟩
  exact Or.inr ⟨port,all_ports port,via_ok.mpr ⟨i,e,f,g,name⟩⟩

theorem query_ok (h : a.Verified m P Q) (rd : a.Reads read) :
    a.query read P x y j=true ↔ (a.drawing P).At x y j := by
  rw [query,Bool.or_eq_true,decide_eq_true_eq,test_ok h rd]
  constructor
  · rintro (p|t|t)
    · exact plain_at p
    · exact Or.inl (Or.inr t)
    exact Or.inr (Or.inr t)
  exact h.cases_at

-- 局部实现只要给线号上界和有向边布尔查询，不需要枚举整张图。
def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => anyBelow f k || f k

theorem anyBelow_true (f : Nat → Bool) (k : Nat) :
    anyBelow f k=true ↔ ∃ i, i<k ∧ f i=true := by
  induction k with
  | zero => simp [anyBelow,Nat.not_lt_zero]
  | succ k ih =>
    rw [anyBelow,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,h,t⟩|t)
      · exact ⟨i,by omega,t⟩
      exact ⟨k,by omega,t⟩
    rintro ⟨i,h,t⟩
    by_cases eq : i=k
    · subst i; exact Or.inr t
    exact Or.inl ⟨i,by omega,t⟩

abbrev Probe := Cell → Nat → Cell → Cell → Bool

def localReader (a : Map) (probe : Probe) (cap : Nat) : Reader :=
  fun b p q j => anyBelow (fun i =>
    (probe b i p q || probe b i q p) && decide (a.label b i=j)) cap

theorem localReader_ok {probe : Probe} {cap : Nat}
    (ok : ∀ b i p q, probe b i p q=true ↔ a.link b i p q)
    (limit : ∀ b i, a.Used b i → i<cap) : a.Reads (a.localReader probe cap) := by
  intro b p q j
  simp only [localReader,anyBelow_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,ok]
  constructor
  · rintro ⟨i,_,t,e⟩; exact ⟨i,t,e⟩
  rintro ⟨i,t,e⟩
  exact ⟨i,limit b i ⟨p,q,t⟩,t,e⟩

#print axioms localReader_ok
#print axioms query_ok
end Map
end Tiles



