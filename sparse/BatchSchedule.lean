-- 去掉静态证书中的清理链和批次时刻。给原始事件起点、终点、分期和供给，自动装配全部登记表。
import sparse.BatchPeriod
import sparse.RatedStatic
namespace RatedLine
open TimedDrain
open SharedLine (Barrier total total_const total_mono total_change total_mul Banded)
open SlideCore
variable {p k J H h D i q a w t u v m r y N L b c cap cheap : Nat}
    {X d stamp recent exc : Dest} {S : Rated.Rate}

def plain (X : Dest) : Spec := ⟨X,fun _ => 0,fun _ => 0,fun _ _ => []⟩

structure Blocks (X d stamp : Dest) (S : Rated.Rate) (recent exc : Dest)
    (N m k L b h H J c cap cheap r : Nat) where
  opens : Dest
  width : Dest
  geometry : Nat → System m k L b
  start : opens 0=0
  endT : opens r=N
  step : ∀ t, t<r → opens (t+1)=opens t+J*width t
  phase : ∀ t, t<r → ∀ j, opens t≤j → j<opens t+J*width t → stamp j=t
  localRate : ∀ t, t<r → ∀ j, opens t≤j → j<opens t+J*width t →
    ∀ q, opens t≤q → q<opens t+J*width t → S j q≤recent q
  otherRate : ∀ t, t<r → ∀ j, opens t≤j → j<opens t+J*width t →
    ∀ q, q<opens t → S j q≤cheap+exc q
  supplies : ∀ t, t<r → SupplyGrid (geometry t) (plain X) d N (opens t) J (width t) c cap

structure Sizes (b h H J c k : Nat) : Prop where
  bpos : 0<b
  bins : k≤2^h
  level : k≤H
  amount : 6*b≤H*c
  stages : 0<J
  count : J≤2^h

theorem SupplyGrid.shift {g : System m k L b} {e : Spec}
    (f : SupplyGrid g (plain X) d N a J w c cap) (eq : e.start=X) :
    SupplyGrid g e d N a J w c cap := by
  cases e with
  | mk start lo hi tags =>
    change start=X at eq
    subst start
    refine ⟨?_,f.targets⟩
    intro t tm
    have old := f.starts t tm
    exact ⟨old.barrier,old.starts,old.strict,old.ends⟩

theorem programmed (z : Sizes b h H J c k)
    (a : Blocks X d stamp S recent exc N m k L b h H J c cap cheap r) :
    ∃ e : Spec, e.start=X ∧
      Phased e d S recent exc stamp N L cheap (grades h) (stocks m h H J cap) N r := by
  obtain ⟨p,ph,room,last⟩ := room_exists h J z.count z.stages
  let u := fun t => (generate (a.geometry t) h).choose
  let e : Spec := ⟨X,fun i => a.opens (stamp i),
    fun i => mark (a.opens (stamp i)) J (a.width (stamp i)) h p i,
    fun i => u (stamp i)⟩
  have parts : ∀ t, t≤r →
      Phased e d S recent exc stamp N L cheap (grades h) (stocks m h H J cap) (a.opens t) t := by
    intro t
    induction t with
    | zero =>
      intro _;rw [a.start];exact .nil
    | succ t ih =>
      intro tr
      have phase := a.phase t tr
      have ok : Sheet e (a.opens t) J (a.width t) h p (u t) := by
        intro i lo hi
        simp only [e,phase i lo hi,and_self]
      have w := (generate (a.geometry t) h).choose_spec
      let reg : Period e d N m k L b h H J c cap (a.opens t) (a.width t) :=
        ⟨a.geometry t,(a.supplies t tr).shift rfl,p,ph,room,last,u t,w.1,w.2,ok⟩
      rw [a.step t tr]
      exact .next (ih (by omega))
        (reg.checked z.bpos z.bins z.level z.amount (a.localRate t tr) (a.otherRate t tr))
        (fun i li hi j lj hj => (phase i li hi).trans (phase j lj hj).symm)
  have endP := parts _ (Nat.le_refl _)
  rw [a.endT] at endP
  exact ⟨e,rfl,endP⟩

structure Raw (X d : Dest) (S : Rated.Rate) (N L : Nat)
    (home : Rated.Map) (ref : Nat → Cell) where
  recent : Dest
  exc : Dest
  cheap : Nat
  stamp : Dest
  m : Nat
  k : Nat
  b : Nat
  h : Nat
  H : Nat
  J : Nat
  c : Nat
  cap : Nat
  periods : Nat
  sizes : Sizes b h H J c k
  blocks : Blocks X d stamp S recent exc N m k L b h H J c cap cheap periods
  width : Nat
  base : Dest
  tax : Dest
  across : Nat
  bands : Banded X d N L width
  costs : ∀ j, j<N → ∀ x, Compatible (plain X) d N L j x →
    dist (ref j) (home x) ≤ base j + slotTax tax x + 2*offset d j x +
      across*otherTime stamp j x

variable {home : Rated.Map} {ref : Nat → Cell}

def Raw.inventory (p : Raw X d S N L home ref) := stocks p.m p.h p.H p.J p.cap
def Raw.fee (p : Raw X d S N L home ref) :=
  allowance N p.periods p.cheap (grades p.h) p.inventory p.recent p.exc
def Raw.terminal (p : Raw X d S N L home ref) :=
  total N p.base + total N p.tax + 4*(L*p.width) +
    p.across*(p.periods*(2*(L+p.periods*p.inventory)))

theorem assemble (p : Raw X d S N L home ref) :
    ∃ e : Spec, e.start=X ∧ ∃ q : Plan e d S N L home ref,
      Rated.PlanFee q=p.fee ∧ q.endFee=p.terminal := by
  obtain ⟨e,eq,done⟩ := programmed p.sizes p.blocks
  cases e with
  | mk start lo hi tags =>
    change start=X at eq
    subst start
    refine ⟨⟨X,lo,hi,tags⟩,rfl,⟨p.recent,p.exc,p.cheap,grades p.h,p.inventory,
      p.periods,p.stamp,p.width,p.base,p.tax,p.across,done,p.bands,?_⟩,rfl,rfl⟩
    intro j hj x comp
    apply p.costs j hj x
    exact ⟨comp.1,comp.2.1,comp.2.2⟩

#print axioms programmed
#print axioms assemble
end RatedLine
