-- 双向清理表的参数只剩各期出入计数。价格表按发车当期计算。
import sparse.CrossPosting
namespace Rated.Mixed.Trip.Packing
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine
open SharedLine (total total_change total_mono total_const total_mul total_add)
variable {k b R s d i j t r u v x y l a c n N P J h H sup cap : Nat}
    {w : Trip k R N P} {q : Mesh k b R s} (p : Packing w n b s q)

def FirstPost (w : Trip k R N P) (b s h H J sup cap : Nat) :=
  Posting (w.Xh b s) (w.Dh b s) w.reflect N (4*k) (k*(b-4)) k b h H J sup cap P
def SecondPost (w : Trip k R N P) (b s h H J sup cap : Nat) :=
  Posting (w.Xv b s) (w.Dv b s) w.time N (4*k) (k*(b-4)) k b h H J sup cap P

variable (ph : FirstPost w b s h H J sup cap) (pv : SecondPost w b s h H J sup cap)

noncomputable def outgoing (pos : 0<N) (ph : FirstPost w b s h H J sup cap) :
    Cross.Raw (w.Xh b s) (w.Dh b s) (hRates N p.current) N (thinSize k b) (p.current 0).h
      (fun j => w.U b s (rev N j)) :=
  ph.raw (fun _ _ _ => rfl) p.capH (p.rowDock (w.bound _ pos))
    (fun _ hj => ⟨_,p.rowDock (w.bound _ (rev_lt hj))⟩)

noncomputable def incoming (pv : SecondPost w b s h H J sup cap) :
    Cross.Raw (w.Xv b s) (w.Dv b s) (vRates p.current) N (thinSize k b) (p.current N).v
      (w.T b s) :=
  pv.raw (fun _ _ _ => rfl) p.capV (p.colDock _)
    (fun j _ => ⟨_,p.colDock (w.time j)⟩)

noncomputable def ready (pos : 0<N) (spare : N+3≤n*n)
    (ph : FirstPost w b s h H J sup cap) (pv : SecondPost w b s h H J sup cap) :
    Routes n N (thinSize k b) (thinSize k b) (clearSquare k b R s)
      (w.Xh b s) (w.Dh b s) (w.Xv b s) (w.Dv b s)
      p.current (switches w b n) (fun _ => 1) (w.U b s) (w.T b s) :=
  ⟨p.schedule,pos,spare,p.outgoing pos ph,p.incoming pv,fun _ hj => w.route q hj⟩

def charged (N P a c W stock b E Y : Nat) :=
  (1+W)*(N*(4*(a+2)+2)+4*E)+P*(W*((maxRate a c+16*b)*stock+4*Y))
def lost (N P L D a c stock E : Nat) :=
  N*(3*a) + E + 4*(L*D) + c*(P*(2*(L+stock)))

theorem price_eq (N P a c W stock b : Nat) (exc old : Dest) :
    Cross.credit N P (maxRate a c+16*b) W stock (recentRate a exc) (extraRate old) =
      charged N P a c W stock b (total N exc) (total N old) := by
  have z : total N (recentRate a exc)=N*(4*(a+2)+2)+4*total N exc := by
    rw [←total_const N,←total_mul,←total_add]
    apply total_change
    intro i _
    unfold recentRate;omega
  unfold Cross.credit charged
  rw [z]
  unfold extraRate
  rw [total_mul]

theorem done_eq (N P L D a c stock : Nat) (exc : Dest) :
    total N (fun _ => 3*a) + total N exc + 4*(L*D) + c*(P*(2*(L+stock))) =
      lost N P L D a c stock (total N exc) := by rw [total_const];rfl

def capStock (k b h H cap : Nat) := Cross.stocks (4*k) k b cap h H
def allowanceH (k b s N P h H cap E Y : Nat) :=
  charged N P (nearPrice s) (oldPrice b) (Cross.windows h) (capStock k b h H cap) b E Y
def terminalH (k b s N P h H cap E : Nat) :=
  lost N P (thinSize k b) (k*(b-4)) (nearPrice s) (oldPrice b) (capStock k b h H cap) E
def terminalV (k b s N P h H cap E : Nat) :=
  lost N P (thinSize k b) (k*(b-4)) (nearPrice s) (oldPrice b) (capStock k b h H cap) E

def booked (k b s n N P h H cap EH EV YH YV : Nat) :=
  N + (2992*(allowanceH k b s N P h H cap EV YV + 10*(N*(4*k)) +
    allowanceH k b s N P h H cap EH YH + 10*(N*(4*k)) + N*98) + P*unitSwap k b n N) +
    terminalH k b s N P h H cap EH + terminalV k b s N P h H cap EV +
    n*(n*n-N)+n*n+n

theorem billed (pos : 0<N) (spare : N+3≤n*n) :
    (p.ready pos spare ph pv).overhead ≤
      booked k b s n N P h H cap (total N p.lossH) (total N p.lossV) (total N p.oldH) (total N p.oldV) := by
  have z := total_switch w b n
  have rows := p.hCount
  have cols := p.vCount
  have angle : total N (fun t => (p.current t).bend)=N*98 := total_const N _
  have ef : (p.ready pos spare ph pv).v.fee =
      allowanceH k b s N P h H cap (total N p.lossV) (total N p.oldV) := price_eq _ _ _ _ _ _ _ _ _
  have eh : (p.ready pos spare ph pv).h.fee =
      allowanceH k b s N P h H cap (total N p.lossH) (total N p.oldH) := price_eq _ _ _ _ _ _ _ _ _
  have th : (p.ready pos spare ph pv).h.terminal =
      terminalH k b s N P h H cap (total N p.lossH) := done_eq _ _ _ _ _ _ _ _
  have tv : (p.ready pos spare ph pv).v.terminal =
      terminalV k b s N P h H cap (total N p.lossV) := done_eq _ _ _ _ _ _ _ _
  rw [Routes.overhead,Routes.billing,ef,eh,th,tv,total_const,Nat.mul_one,angle]
  unfold booked
  omega

#print axioms billed
end Rated.Mixed.Trip.Packing


