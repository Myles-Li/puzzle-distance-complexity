-- SPDX-License-Identifier: MIT
import MDBLog
/-!
每次访问从日志提取本门的调用字，再坐标逆变换、逐表试验、正变换输出。
门表的每步只查固定的内部格与端口表。visitCheck 的递归在候选的访问表
耗尽时立即停止。即使调用字过长，也只对逆变换收取相应线性成本。
-/
namespace MDBudget.Output
open MDVisit MDJoin MDCalls
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000

def extract {I : Type} [DecidableEq I] (i : I) : Log I → Bill Word
  | [] => ⟨[],1⟩
  | (j,e)::cs =>
    let r := extract i cs
    ⟨if j=i then e::r.val else r.val,r.time+2⟩

theorem extract_ok {I : Type} [DecidableEq I] (i : I) (cs : Log I) :
    (extract i cs).val=select i cs ∧ (extract i cs).time=2*cs.length+1 ∧
    (select i cs).length≤cs.length := by
  induction cs with
  | nil => simp [extract,select]
  | cons t cs ih =>
    obtain ⟨j,e⟩ := t
    simp only [extract,select,ih.1,ih.2.1,List.length_cons,Nat.mul_succ]
    split <;> simp only [List.length_cons,true_and] <;> omega

def tariff : List Word → Nat
  | [] => 1
  | w::ws => 4*w.length+4+tariff ws

def tariffAll : List (List Word) → Nat
  | [] => 1
  | ws::p => 2*tariff ws+2+tariffAll p

def repaint (m : Mount) := Bill.each (fun w : Word => Bill.each
  (fun t => Bill.one (m.pair t)) w)

theorem repaint_ok (m : Mount) (ws : List Word) :
    (repaint m ws).val=ws.map m.map ∧ (repaint m ws).time≤tariff ws := by
  constructor
  · simp only [repaint,Bill.each_val,Bill.one,Mount.map]
    rfl
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    unfold repaint at *
    rw [Bill.each,tariff]
    dsimp only
    rw [Bill.each_uniform (fun t => Bill.one (m.pair t)) w 1 (fun _ _ => rfl)]
    omega

def matchRows (p : Piece) (m : Mount) (cs : Word) : List (List Word) → Bill (List Word)
  | [] => ⟨[],1⟩
  | u::us =>
    let r := if visitCheck p cs u then repaint m u else matchRows p m cs us
    ⟨r.val,tariff u+2+r.time⟩

theorem matchRows_ok (p : Piece) (m : Mount) (cs : Word) (us : List (List Word)) :
    (matchRows p m cs us).val=(lookup p cs us).map m.map ∧
    (matchRows p m cs us).time≤tariffAll us := by
  induction us with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons u us ih =>
    rw [matchRows,lookup,tariffAll]
    split <;> dsimp only
    · have q := repaint_ok m u
      exact ⟨q.1,by omega⟩
    exact ⟨ih.1,by omega⟩

def localPlan (p : Piece) (m : Mount) (cs : Word) (us : List (List Word)) :=
  (Bill.each (fun t => Bill.one (m.inv.pair t)) cs).bind (fun a => matchRows p m a us)

theorem localPlan_ok (p : Piece) (m : Mount) (cs : Word) (us : List (List Word)) :
    (localPlan p m cs us).val=(lookup p (m.inv.map cs) us).map m.map ∧
    (localPlan p m cs us).time≤2*cs.length+tariffAll us+2 := by
  rw [localPlan,Bill.bind]
  dsimp only
  rw [Bill.each_uniform (fun t => Bill.one (m.inv.pair t)) cs 1 (fun _ _ => rfl),
    Bill.each_val]
  have bound := matchRows_ok p m (m.inv.map cs) us
  change _ ∧ _ + (matchRows p m (m.inv.map cs) us).time + 1 ≤ _
  exact ⟨bound.1,by omega⟩

theorem tariff_limit {p : Piece} (h : Kind p) :
    tariffAll (program p)≤650 ∧ p.core.length≤5 ∧ p.ins.length≤3 ∧ p.outs.length≤3 := by
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem backup_limit : tariffAll (Guard.detour++escapeProgram)≤650 := by decide

#print axioms tariff_limit
#print axioms backup_limit


theorem strict_cost {p : Piece} (h : Kind p) (m : Mount) (cs : Word) :
    (localPlan p m cs (program p)).val=serve m p cs ∧
    (localPlan p m cs (program p)).time≤2*cs.length+652 := by
  have a := localPlan_ok p m cs (program p)
  have b := (tariff_limit h).1
  exact ⟨a.1,by omega⟩

theorem extra_cost (m : Mount) (cs : Word) :
    (localPlan backup m cs (Guard.detour++escapeProgram)).val=Guard.bail m cs ∧
    (localPlan backup m cs (Guard.detour++escapeProgram)).time≤2*cs.length+652 := by
  have a := localPlan_ok backup m cs (Guard.detour++escapeProgram)
  have b := backup_limit
  exact ⟨a.1,by omega⟩

open MDGrid MDGrid.Tables
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def door (paid : Bool) (g : Node T C (Crossing N)) (m : Mount) (cs : Word) :=
  if paid=true ∧ g=(.inl N.guard) then localPlan backup m cs (Guard.detour++escapeProgram)
  else localPlan (piece N.guard g) m cs (program (piece N.guard g))

theorem door_ok (paid : Bool) (g : Node T C (Crossing N)) (cs : Word) :
    (door N paid g (fixtures N g) cs).val =
      RouteBook.write (layout N) N.guard (fixtures N) paid (.inl g) cs ∧
    (door N paid g (fixtures N g) cs).time ≤ 2*cs.length+652 := by
  have strict := strict_cost (RouteBook.kind N.guard g) (fixtures N g) cs
  rcases g with t|(c|x)
  · simp only [door,Sum.inl.injEq,RouteBook.write]
    split
    · exact extra_cost _ _
    exact strict
  · simp [door,RouteBook.write]
    exact strict
  simp [door,RouteBook.write]
  exact strict



def stroke (a b : Cell) : List Cell → Bill Word
  | [] => ⟨[(a,b)],1⟩
  | x::xs =>
    let t := stroke x b xs
    ⟨(a,x)::t.val,t.time+1⟩

theorem stroke_ok (a b : Cell) (l : List Cell) :
    (stroke a b l).val=roadWalk a l b ∧ (stroke a b l).time=l.length+1 := by
  induction l generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih => simp only [stroke,roadWalk,(ih x).1,(ih x).2,List.length_cons,and_self]

def plan (b : Data N) (paid : Bool) (cs : Journal N) :
    Units T C (Crossing N) → Bill (List Word)
  | .inl g =>
    let m := fixture N b g
    let v := extract (.inl g) cs
    let r := door N paid g m.val v.val
    ⟨r.val,m.time+v.time+r.time+3⟩
  | .inr i =>
    let p := post N b i
    let q := post N b p.val.2.2.2
    let r := stroke p.val.2.1 q.val.1 p.val.2.2.1
    ⟨[r.val],p.time+q.time+r.time+3⟩

theorem plan_ok (paid : Bool) (cs : Journal N) (i : Units T C (Crossing N)) :
    (plan N (spec N) paid cs i).val=
      RouteBook.plans (layout N) N.guard (fixtures N) paid cs i ∧
    (plan N (spec N) paid cs i).time≤3*size N+4*cs.length+660 := by
  rcases i with g|i
  · have m := fixture_ok N g
    have e := extract_ok (.inl g) cs
    have d := door_ok N paid g (select (.inl g) cs)
    simp only [plan,m.1,e.1,e.2.1]
    exact ⟨d.1,by omega⟩
  have p := post_ok N i
  have q := post_ok N ((split N).next i)
  have sz := mid_short N i
  simp only [plan,p.1,q.1,(stroke_ok _ _ _).1,(stroke_ok _ _ _).2]
  exact ⟨rfl,by omega⟩

#print axioms plan_ok

end MDBudget.Output
