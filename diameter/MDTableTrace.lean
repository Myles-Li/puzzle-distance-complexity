-- SPDX-License-Identifier: MIT
-- 单条原线从末端向前连接，每次只复制新块的短前缀。
-- 向前遍历拼好的段时，当前段的终点直接给下一段的入端。
import MDTableCurve
namespace MDGrid.Tables
open MDScene DirectedTRVB MDBudget Rope
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def fuse (w : Nat) (db : Directory N) (x : Arc N) :
    List (Rail T C) → Rope (Crossing N) → Rope (Crossing N)
  | [],a => a
  | b::l,a => (stamped N w db x b).join (fuse w db x l a)

theorem fuse_eq (x : Arc N) (l : List (Rail T C)) (a : Rope (Crossing N))
    (m : ∀ b∈l, b∈course N x.pin) :
    fuse N (width N) (reference N) x l a=path N l a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [fuse,stamped_eq _ _ _ (m b (by simp)),ih (fun b h => m b (List.mem_cons_of_mem _ h)),path]

def assemble (w : Nat) (db : Directory N) (x : Arc N) :=
  let t := Rope.done (X:=Crossing N) (arm N (N.wire x.pin) false).rev
  (Rope.done (arm N x.pin true)).join (fuse N w db x (fanout N x) t)

theorem assemble_eq (x : Arc N) :
    assemble N (width N) (reference N) x=cable N x.pin := by
  dsimp only [assemble]
  rw [fan_spec,fuse_eq _ _ _ _ (fun _ m => m)]
  rfl

def dump (d : WidePin N) : WidePin N → Spot → Rope (Crossing N) → List (Leg N)
  | s,b,.done p => [(s,b,p.start,p.mid,d)]
  | s,b,.more p z t => (s,b,p.start,p.mid,cross z)::dump d (cross z) p.stop t

def taken (i : WidePin N) := records N (cable N) i

theorem leg_eq (s : WidePin N) : leg N s =
    (s,(layout N).inp s,(taken N s).1.start,(taken N s).1.mid,(taken N s).2) := by
  unfold taken
  have u := ((sound N).pieces s).1
  rw [u]; rfl

theorem dump_eq (d s : WidePin N) (r : Rope (Crossing N))
    (a : Aligned (taken N) d s r) :
    dump N d s ((layout N).inp s) r=(starts s r).map (leg N) := by
  induction r generalizing s with
  | done p =>
    change [(s,(layout N).inp s,p.start,p.mid,d)]=[leg N s]
    rw [leg_eq,show taken N s = (p,d) from a]
  | more p z t ih =>
    have k : (taken N s).1.stop=(layout N).inp (taken N s).2 :=
      ((sound N).pieces s).2.1
    rw [a.1] at k
    change p.stop = (layout N).inp (cross z) at k
    rw [dump,k,ih _ a.2]
    change _=leg N s :: (starts (cross z) t).map (leg N)
    rw [leg_eq,a.1]

structure Page where
  line : List (Leg N)
  via : Via N

def page (w : Nat) (db : Directory N) (x : Arc N) : Page N :=
  let r := assemble N w db x
  ⟨dump N (low (N.wire x.pin)) (low x.pin) (nose N x.pin false) r,(x.pin,r.marks)⟩

def ideal (i : Pin T C) : Page N :=
  ⟨(origins N i).map (leg N),(i,(split N).via i)⟩

theorem page_eq (x : Arc N) :
    page N (width N) (reference N) x=ideal N x.pin := by
  have z : nose N x.pin false=(layout N).inp (low x.pin) := (socket_low N x.pin false).symm
  unfold ideal
  simp only [page,assemble_eq,z]
  have a : Aligned (taken N) (low (N.wire x.pin)) (low x.pin) (cable N x.pin) :=
    (sound N).agree _
  rw [dump_eq _ _ _ _ a]
  rfl

end MDGrid.Tables
