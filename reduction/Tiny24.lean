-- SPDX-License-Identifier: MIT
import TinyDigits

/-!
24 数码实例。表内 0 表示空格，方向按空格移动，逐步从初盘复原到目标盘。
由目标盘回溯证书，先证明初盘确实填满且每一步均为实盘交换。
最优性由前述封闭矩形引理独立给出。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Tiny
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def start : Nat := 32866452426714419202533026008988297739
def goal : Nat := 31514183825144144899313569262671561752
def S := board start
def display : List Nat := [13,9,10,11,8,3,18,22,5,4,2,0,21,19,14,7,1,6,15,20,17,12,16,23,24]
def answer := "DRUUURRDLLLULDDRDRUULURRRDLLLULDDDRDRUUUULLDDRULDRDDLURDRRRULURDD"

def atCell (x : Normal 5) (t : Nat) : XY :=
  if h : 1≤t ∧ t≤24 then x.1 ⟨t-1,by omega⟩ else x.2

theorem instance_table : display.length=25 ∧ ∀ i : Fin 25,
    display.get! i.val ≤ 24 ∧ atCell S (display.get! i.val)=xy i.val := by decide

theorem goal_layout : board goal=rowGoal 5 := by
  refine Prod.ext ?_ rfl
  have e : ∀ i : Number 5, digit (goal/32) i.val=i.val := by decide
  funext i; exact congrArg xy (e i)

def arrow (s t : XY) : Char :=
  if s.1<t.1 then 'D' else if t.1<s.1 then 'U' else if s.2<t.2 then 'R' else 'L'

inductive Follows : Normal 5 → List Char → Normal 5 → Prop
  | stay {x} : Follows x [] x
  | move {x y z w} (step : RealEdge 5 x y) (rest : Follows y w z) :
      Follows x (arrow x.2 y.2 :: w) z

theorem Follows.path {x y w} (p : Follows x w y) :
    Walk (RealEdge 5) x w.length y := by
  induction p with
  | stay => exact .root
  | move e _ ih => exact Walk.cons e ih

def replay (c : Nat) : List (Nat × Nat) → List Char → Bool
  | [], [] => decide (c=goal)
  | (t,d)::rest, a::w =>
      check d c t && decide (a=arrow (board c).2 (board d).2) && replay d rest w
  | _, _ => false

theorem replay_ok {c p w} (checklist : replay c p w=true) :
    Belt.Solid 5 (board c) ∧ Follows (board c) w (rowGoal 5) := by
  induction p generalizing c w with
  | nil =>
    cases w with
    | nil =>
      have e : c=goal := of_decide_eq_true checklist
      rw [e,goal_layout]
      exact ⟨goal_full (by decide),.stay⟩
    | cons => contradiction
  | cons pair rest ih =>
    obtain ⟨t,d⟩ := pair
    cases w with
    | nil => contradiction
    | cons a w =>
      simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at checklist
      obtain ⟨⟨h,rfl⟩,tail⟩ := checklist
      obtain ⟨full,run⟩ := ih tail
      obtain ⟨e,new⟩ := check_sound full h
      exact ⟨new,.move (edge_rev e) run⟩

def trace : List (Nat × Nat) := [
  (0,32866452426714419202533026008988297584),
  (5,32866452426714419202533026007914555761),
  (20,32866655250810455719237265480427415916),
  (21,32873145621883624253772928600838941031),
  (9,32873145621883624253778558100373154146),
  (10,32873145621883624253742529303354190179),
  (7,32873145621883624253742528203842562404),
  (3,32873145621883624253742528203837319529),
  (4,32873145621883624253742528203870873960),
  (9,32873145621883624253743654103777716583),
  (17,32873145623121564293029034378676840806),
  (8,32873145623121564293029210300537284961),
  (12,32873145623121564329922698447956388192),
  (2,32873145623121564329922698447956224357),
  (1,32873145623121564329922698447956219242),
  (0,32873145623121564329922698447956219211),
  (5,32873145623121564329922698442587510096),
  (20,32873105058302357026581850548084938065),
  (21,32879595429375525561117513668496463180),
  (17,32879595435565225757544415042992084295),
  (8,32879595435565225757544450227364173126),
  (12,32879595435565225942011890964459689281),
  (10,32879595435565225941975862167440725314),
  (7,32879595435565225941975861067929097539),
  (3,32879595435565225941975861067928048964),
  (4,32879595435565225941975861067760276809),
  (9,32879595435565225941976986967667119432),
  (8,32879595435565225941977022152039208263),
  (12,32879595435565225978870510299458311494),
  (10,32879595435565225979050654284553131329),
  (2,32879595435565225979050654284553164096),
  (1,32879595435565225979050654284553158981),
  (0,32879595435565225979050654284553158826),
  (6,32879595435565225979050654112754466991),
  (20,32879554870746018675709806218251894960),
  (11,32879554870746018669945198695217660085),
  (15,32879554870744809744125584066042953910),
  (21,32886045241817978278661247186454479025),
  (17,32886045248007678475088148560950100140),
  (12,32886045248007678659555589298045616295),
  (7,32886045248007678659555594795603755170),
  (2,32886045248007678659555594795603787937),
  (1,32886045248007678659555594795603788960),
  (0,32886045248007678659555594795603788805),
  (6,32886045248007678659555594623805096970),
  (5,32886045248007678659555594622731355147),
  (10,32886045248007678659735738607826174982),
  (6,32886045248007678659735738642185913349),
  (5,32886045248007678659735738636817204234),
  (10,32886045248007678659699709839798240267),
  (11,32886045248007678653935102316764005392),
  (15,32886045248001634024837029170890474517),
  (16,32886045248040319651064697304481072148),
  (20,32886248072136356167768936776993932303),
  (15,32886248072135147241949322147819226128),
  (16,32886248071941719110810981479866237973),
  (21,32884949997727085403903848855783932950),
  (22,32843411622858806782875604885150172183),
  (23,31514183627073890909971797824869827608),
  (19,31514189965326892051118805308385854483),
  (14,31514189965326929830050668265547564050),
  (18,31514190163397336115711512249407439885),
  (13,31514190163397334935119891531996136462),
  (14,31514190163397146040460576746187588627),
  (19,31514183825144144899313569262671561752)]

theorem play : Belt.Solid 5 S ∧ Follows S answer.toList (rowGoal 5) :=
  replay_ok (c := start) (p := trace) (by decide)

theorem length_answer : answer.toList.length=65 := by decide

theorem cost : score 5 S=63 := by decide

def region (v : XY) := 3≤v.1 ∧ v.1≤4 ∧ 4≤v.2 ∧ v.2≤5

theorem closed : ClosedTiles 5 region S := by
  refine ⟨?_,⟨⟨13,by decide⟩,?_,?_⟩⟩
  · intro i h
    simp only [region,rowGoal,cell] at h
    have u : i.val=13 ∨ i.val=14 ∨ i.val=18 ∨ i.val=19 := by omega
    change region (xy (digit (start/32) i.val))
    rcases u with a|a|a|a <;> rw [a] <;> unfold region <;> decide
  · unfold region; decide
  · decide

theorem optimal : Exact (RealEdge 5) S (rowGoal 5) 65 := by
  constructor
  · rw [← length_answer]
    exact play.2.path
  intro k w
  have lower := closed_bound (by decide) (by decide)
    (rectangle 3 4 4 5) closed w
  rw [cost] at lower
  exact lower


/-- 同时核对行序题面、实际解、距离，以及曼哈顿值。 -/
theorem result :
    (display.length=25 ∧ ∀ i : Fin 25,
      display.get! i.val ≤ 24 ∧ atCell S (display.get! i.val)=xy i.val) ∧
    Belt.Solid 5 S ∧ Follows S answer.toList (rowGoal 5) ∧ answer.toList.length=65 ∧
    Exact (RealEdge 5) S (rowGoal 5) 65 ∧ score 5 S=63 :=
  ⟨instance_table,play.1,play.2,length_answer,optimal,cost⟩

#print axioms result

end Geo.Tiny
