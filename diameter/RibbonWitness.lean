-- SPDX-License-Identifier: MIT
-- 从最终可选槽沿替换历史返回唯一原槽和一个反相位。无需展开整棵依赖树。
import RibbonQueries
import AIGTable
namespace ArcNet.Source
open Wire Wire.Site Marked
variable {A B : Type}

abbrev Bit (A : Type) := Arc A × Bool

def flip (b : Bool) (x : Bit A) : Bit A := (x.1,if b then !x.2 else x.2)
def pull (p : Pair A) (e : Arc (Site A)) : Arc A :=
  match e.1 with
  | old v => (v,e.2)
  | _ => if e.2 then p.a else p.b

def render (k : Arc A → Bool) (x : Bit A) := if x.2 then !(k x.1) else k x.1

theorem render_flip (k : Arc A → Bool) (b : Bool) (x : Bit A) :
    render k (flip b x) = (b == !(render k x)) := by
  cases b <;> cases t : x.2 <;> cases v : k x.1 <;> simp [render,flip,t,v]

def column (p : Pair (Site B)) (f : Arc (Site B) → Bit A)
    (e : Arc (Site (Site B))) :=
  let y := Fork.alternate.back e
  match y.1 with
  | old top | old high | old low | old bot => flip y.2 (f p.a)
  | _ => f (Fork.drop y.1,y.2)

theorem render_column (p : Pair (Site B)) (f : Arc (Site B) → Bit A)
    (e : Arc (Site (Site B))) (k : Arc A → Bool) :
    render k (column p f e) =
      Fork.newBits (fun u => render k (f u)) p e := by
  unfold column Fork.newBits Iso.push
  generalize Fork.alternate.back e = y
  obtain ⟨v,i⟩ := y
  cases v
  case' old u => cases u
  all_goals first | rfl | exact render_flip k _ _

theorem render_tie (p : Pair B) (f : Arc B → Bit A) (e : Arc (Site B)) (k : Arc A → Bool) :
    render k (f (pull p e)) = Wire.extend p (fun u => render k (f u)) e := by
  obtain ⟨v,i⟩ := e
  cases v <;> cases i <;> rfl

variable {g : Network A} {l : List (Pair A)}
    {f : Network B} {r : List (Pair B)} {φ : A → B}

def trace {B : Type} {f : Network B} {r : List (Pair B)} {φ : A → B}
    (p : Plan g l f r φ) : Arc B → Bit A :=
  match p with
  | .start => fun e => (e,false)
  | .reorder step _ => trace step
  | @Plan.tie _ _ _ _T _eq _F x _r _s _φ0 step _ => fun e => trace step (pull x e)
  | .cross (p := x) step => column x (trace step)

theorem trace_ok (p : Plan g l f r φ) (k : Arc A → Bool) :
    (fun e => render k (trace p e)) = p.fill k := by
  induction p with
  | start => rfl
  | reorder _ _ ih => exact ih
  | @tie T eq f x r s φ step rt ih =>
    funext e
    simp only [Plan.fill,trace,render_tie]
    exact congrArg (fun q => Wire.extend x q e) ih
  | @cross T f x r φ step ih =>
    funext e
    simp only [Plan.fill,trace,render_column]
    exact congrArg (fun q => Fork.newBits q x e) ih
end ArcNet.Source
#print axioms ArcNet.Source.trace_ok

namespace AIG.Frame
open ArcNet Bosboom DirectedTRVB Junction
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}
    {f : Network B} {φ : Vertex I G → B}

def labelFast (p : Program d is gs z f φ) (x : I → Bool) :=
  let w := Table.lifted d gs x
  let k := choice (formula d) w
  (portIso φ (anchor z)).push (fun e => Source.render k (Source.trace p e))

theorem labelFast_ok (l : Layers d) (p : Program d is gs z f φ) (x : I → Bool) :
    labelFast p x = realizedK p (anchor z) (liftInputs l x) := by
  simp only [labelFast,Table.lifted_ok l,realizedK,Source.trace_ok]

def graphFast (p : Program d is gs z f φ) :=
  collapsed (Probe.network p) φ (anchor z)

theorem graphFast_ok (p : Program d is gs z f φ) :
    graphFast p = collapsed f φ (anchor z) := by rw [graphFast,Probe.identical]

def witnessFast (p : Program d is gs z f φ) (x : I → Bool) :=
  DirectedTRVB.build (data p) (graphFast p) true (x z) (fun _ => 0)
    (Cubic.insert (labelFast p x))

theorem witnessFast_ok (l : Layers d) (p : Program d is gs z f φ) (x : I → Bool) :
    witnessFast p x = build l p x := by
  rw [witnessFast,graphFast_ok,labelFast_ok l,build]

theorem forward_fast (l : Layers d) (p : Program d is gs z f φ) {x : I → Bool}
    (h : eval l x = true) :
    let a := packed p
    let ws := witnessFast p x
    a.Accepts (x z) ws ∧ a.decode ws = x ∧ a.Labels ws x := by
  rw [witnessFast_ok l]
  exact forward l p h

theorem single_query (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I)
    (b : Bool) (e : Marked.Arc (blueprint d is gs z).q.T) :
    let q := (blueprint d is gs z).q
    let m := AIG.ports is gs
    let u := Probe.query q.plan b e
    u.edge = Probe.original q.net b e ∧ 2*u.calls ≤ 5*(m*m)+2 := by
  have step {t c m n k : Nat} (h : t=m+4*k) (r : c=k) (s : 2*k+m≤m*m)
      (w : n≤t+c+1) : 2*n≤5*(m*m)+2 := by omega
  have z₀ := exact_plan d is gs z
  have a := Probe.agrees (blueprint d is gs z).q.plan b e
  exact ⟨a.1,step z₀.1 z₀.2 (columns_bound d is gs z) a.2⟩

end AIG.Frame
#print axioms AIG.Frame.forward_fast
#print axioms AIG.Frame.single_query

