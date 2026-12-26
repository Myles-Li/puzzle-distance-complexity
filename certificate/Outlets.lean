-- SPDX-License-Identifier: MIT
-- 把交口几何与可由单端启动的具体管型联系起来。
import HeadPack
import ShiftTips
import Cross

namespace Upper
open TileCharge Units Pipe Side
open Physical (Ports)

-- 允许的入口只有已构造的管型。每个构造子仅需静态的门、接缝、朝向与拼圈。
inductive Outlet : Net → Cell → Prop where
  | plain {a : Mosaic} {s : List Hop} {p : Cell} {d : Side} :
      a.Wound s → a.Free p d → Outlet (net s) (cap p d)
  | rotated {q : Net} {x : Cell} (i : Bool) :
      Outlet q x → Outlet (Corner.mirror i q) (Corner.flip i x)
  | switch {a : Diagonal.Halves} {s : Bool → List Hop} {b z : Bool} {p : Cell} {d : Side} :
      a.Legal → (∀ j, (a.part j).Wound (s j)) → (a.part b).Free p d →
      Outlet (a.build s b z) (cap p d)
  | tail {a : Mosaic} {s : List Hop} {e : Int} {i : Bool} {p : Cell} {d : Side} :
      a.Wound s → (∀ q, Big (Corner.endBlock e) q → a.Occ q) → a.Free p d →
      Outlet (Corner.branch e i true s) (Corner.flip i (cap p d))

theorem Outlet.light {q : Net} {x : Cell} (h : Outlet q x)
    {P : Cell → Prop} (cl : Closed q P) (p : Open P x) : All P q := by
  induction h generalizing P with
  | plain w door => exact w.enter door cl p
  | rotated i _ ih =>
    exact Corner.flip_all (ih (Corner.flip_closed cl) ((Corner.flip_open i).mp p))
  | switch h w door => exact Diagonal.Halves.ignite h w door cl p
  | tail w body door => exact Corner.tail_start w body door cl p

def num (t : Ports) : Side → Nat
  | west => t.w
  | east => t.e
  | north => t.n
  | south => t.s

theorem num_iff {t : Ports} {i : Nat} : i ∈ t.ids ↔ ∃ d, num t d = i := by
  simp [Physical.Ports.ids]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨west,rfl⟩
    · exact ⟨east,rfl⟩
    · exact ⟨north,rfl⟩
    · exact ⟨south,rfl⟩
  · rintro ⟨d,rfl⟩
    cases d <;> simp [num]

def slot (t : Ports) (D : Nat) (k : Int) : Side → Cell
  | west  => (t.origin.1 + (3-4*(D:Int)-t.dw),t.origin.2+k)
  | east  => (t.origin.1 + (4*(D:Int)+t.de),t.origin.2+k)
  | north => (t.origin.1+k,t.origin.2 + (3-4*(D:Int)-t.dn))
  | south => (t.origin.1+k,t.origin.2 + (4*(D:Int)+t.ds))

-- 每个面的偏移可以独立设置。普通管及镜像管各用两个中格中的一个。
structure Router where
  port : Ports
  mark : Side → Int

namespace Router

def gate (r : Router) (D : Nat) (d : Side) := slot r.port D (r.mark d) d

def valid (r : Router) := ∀ d, 0 ≤ r.mark d ∧ r.mark d ≤ 3

def face (r : Router) : Side → Cross.Face
  | west  => ⟨r.mark east, r.mark north,r.mark south⟩
  | east  => ⟨r.mark west, r.mark north,r.mark south⟩
  | north => ⟨r.mark south,r.mark west,r.mark east⟩
  | south => ⟨r.mark north,r.mark west,r.mark east⟩

def vertical : Side → Bool | north | south => true | _ => false
def right : Side → Bool | east | south => true | _ => false

def star (r : Router) (D : Nat) (d : Side) := Cross.atPorts r.port D (vertical d) (r.face d)
def chain (r : Router) (D : Nat) (d : Side) := (r.star D d).net

variable {r : Router} {D : Nat}

theorem face_ok (h : r.valid) (d : Side) : (r.face d).ok := by
  cases d
  · exact ⟨(h south).1,(h south).2,(h west).1,(h west).2,h east⟩
  · exact ⟨(h west).1,(h west).2,(h north).1,(h north).2,h south⟩
  · exact ⟨(h north).1,(h north).2,(h west).1,(h west).2,h east⟩
  · exact ⟨(h east).1,(h east).2,(h north).1,(h north).2,h south⟩

theorem radial (h : r.valid) (depth : 0 < D) (d : Side) : (r.star D d).Valid :=
  Cross.valid_ports _ depth _ (face_ok h _)

theorem counts (h : r.valid) (depth : 0 < D) (d : Side) :
    total Unit.boxes (r.chain D d) = 0 ∧
    total Unit.dots (r.chain D d) = 16*D-9+r.port.toll :=
  ⟨(Cross.count (radial h depth d)).1,Cross.fee _ depth _ (face_ok h _)⟩

theorem start (r : Router) (D : Nat) (d : Side) :
    (r.star D d).start (right d) = slot r.port D (r.mark d.opp) d := by
  cases d <;> rfl

theorem feed {P : Cell → Prop} {d : Side} (h : r.valid) (depth : 0 < D)
    (cl : Closed (r.chain D d) P) (entry : P (slot r.port D (r.mark d.opp) d)) :
    All P (r.chain D d) ∧ ∀ f, f ≠ d → Open P (r.gate D f) := by
  rw [← start] at entry
  obtain ⟨all,across,up,down⟩ := Cross.drive (radial h depth _) cl entry
  refine ⟨all,?_⟩
  intro f diff
  cases d <;> cases f <;> first | exact False.elim (diff rfl) | exact across | exact up | exact down

-- 不依赖父臂的统一占格外包。只用两条宽四格的十字带。
def zone (r : Router) (D : Nat) (p : Cell) :=
  r.port.origin.1 + (3-4*(D:Int)-r.port.dw) < p.1 ∧
  p.1 < r.port.origin.1 + (4*(D:Int)+r.port.de) ∧
  r.port.origin.2 + (3-4*(D:Int)-r.port.dn) < p.2 ∧
  p.2 < r.port.origin.2 + (4*(D:Int)+r.port.ds) ∧
  ((r.port.origin.1 ≤ p.1 ∧ p.1 ≤ r.port.origin.1 + 3) ∨
   (r.port.origin.2 ≤ p.2 ∧ p.2 ≤ r.port.origin.2 + 3))

theorem in_zone (h : r.valid) (depth : 0 < D) {d : Side} {p : Cell}
    (hit : Has (r.chain D d) p) : r.zone D p := by
  obtain ⟨x,y,rfl,l,w,t,b,line⟩ := Cross.bound (radial h depth d) hit
  have f := face_ok h d
  unfold Cross.Face.ok at f
  unfold star at *
  cases eq : vertical d <;> simp only [eq,Cross.atPorts,Frame.pt,zone,if_true,
    Bool.false_eq_true,if_false] at * <;> omega

-- 指定管在给定交口的实际接面。外格四个接点都可向外供路，子管还须是可触发管型。
def Installed (r : Router) (D : Nat) (bank : Nat → Net) (u : Junction.Tubes) :=
  r.valid ∧
  (∀ d k, 0 ≤ k → k ≤ 3 → Has (bank (num r.port d)) (slot r.port D k d)) ∧
  ∀ d, num r.port d ∈ u → Outlet (bank (num r.port d)) (r.gate D d)

theorem spread {bank : Nat → Net} {u : Junction.Tubes} {P : Cell → Prop} {d : Side}
    (installed : r.Installed D bank u) (depth : 0 < D)
    (chain_cl : Closed (r.chain D d) P)
    (bank_cl : ∀ j, j ∈ u → Closed (bank j) P)
    (lit : All P (bank (num r.port d))) :
    All P (r.chain D d) ∧ ∀ j, j ∈ u → j ∈ r.port.ids → All P (bank j) := by
  have bounds := installed.1 d.opp
  have pin := lit _ (installed.2.1 d _ bounds.1 bounds.2)
  obtain ⟨all,out⟩ := feed installed.1 depth chain_cl pin
  refine ⟨all,?_⟩
  intro j mem inStar
  obtain ⟨f,rfl⟩ := num_iff.mp inStar
  by_cases eq : f = d
  · rwa [eq]
  · exact (installed.2.2 f mem).light (bank_cl _ mem) (out _ eq)

#print axioms Outlet.light
#print axioms in_zone
#print axioms spread
end Router
end Upper
