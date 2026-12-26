-- SPDX-License-Identifier: MIT
import Faces
namespace Tiles.Blocks
open Tiles Face TileCharge Coarse

def void : Chart := ⟨[],[],[],false⟩

def four (f : Face) (a b c d : Nat) : List (Port × Nat) :=
  [(f.socket 0,a),(f.socket 1,b),(f.socket 2,c),(f.socket 3,d)]
def two (f : Face) (a b : Nat) : List (Port × Nat) :=
  [(f.socket 1,a),(f.socket 2,b)]

def first : Chart :=
  ⟨[⟨0,(0,0),[(24,0),(24,20),(64,20)]⟩,
    ⟨1,(1,1),[(20,1),(20,28),(64,28)]⟩,
    ⟨2,(1,1),[(1,36),(64,36)]⟩,
    ⟨3,(0,0),[(0,44),(64,44)]⟩],[],four .e 0 1 2 3,true⟩

def last : Chart :=
  ⟨[⟨0,(0,20),[(28,20),(28,0)]⟩,
    ⟨1,(0,28),[(36,28),(36,0)]⟩,
    ⟨2,(0,36),[(48,36),(48,28),(64,28)]⟩,
    ⟨3,(0,44),[(56,44),(56,36),(64,36)]⟩],[],
    four .w 3 2 1 0 ++ two .n 0 1 ++ two .e 2 3,false⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem void_ok : void.ok=true := by decide
theorem first_ok : first.ok=true := by decide
theorem last_ok : last.ok=true := by decide
#print axioms first_ok
#print axioms last_ok

def joint (f g : Face) (j : Nat) (a : Fin 4) : Trace :=
  let p := (f.socket a).foot
  let q := (g.socket (rev a)).foot
  ⟨j,p,if f.opposite=g then [q] else
    [if (f.socket a).axis then (p.1,q.2) else (q.1,p.2),q]⟩

def wide (f g : Face) : Chart :=
  ⟨[joint f g 0 0,joint f g 1 1,joint f g 2 2,joint f g 3 3],[],
    four f 0 1 2 3 ++ four g 3 2 1 0,false⟩

def thin (f g : Face) : Chart :=
  ⟨[joint f g 0 1,joint f g 1 2],[],two f 0 1 ++ two g 1 0,false⟩

theorem wide_ok {f g : Face} (h : f≠g) : (wide f g).ok=true := by
  cases f <;> cases g <;> first | contradiction | decide

theorem thin_ok {f g : Face} (h : f≠g) : (thin f g).ok=true := by
  cases f <;> cases g <;> first | contradiction | decide

-- 旋转和左右翻折只用于生成坐标，检查的是变换后的实际格边。
def turn (f : Face) (x : Cell) : Cell :=
  match f with
  | .n => x | .e => (64-x.2,x.1)
  | .s => (64-x.1,64-x.2) | .w => (x.2,64-x.1)

def reflect (b : Bool) (x : Cell) : Cell := if b then (64-x.1,x.2) else x

def move (f : Face) (b : Bool) (l : Trace) : Trace :=
  ⟨l.num,turn f (reflect b l.start),l.tail.map (fun x => turn f (reflect b x))⟩

def head (f : Face) (b : Bool) (x : Cell) (l r t u : Nat) : Fork :=
  let p := turn f (reflect b x)
  let a := if b then r else l
  let c := if b then l else r
  match f with
  | .n => ⟨p,a,c,t,u⟩
  | .e => ⟨p,u,t,a,c⟩
  | .s => ⟨p,c,a,u,t⟩
  | .w => ⟨p,t,u,c,a⟩

def petal (f g : Face) := decide (g.gap f=1)

def dais (f g : Face) :=
  head f (petal f g) (32,32)
    (if petal f g then 1 else 0) (if petal f g then 3 else 2)
    (if petal f g then 0 else 1) (if petal f g then 2 else 3)

def star (f g : Face) : Chart :=
  let b := petal f g
  let lines : List Trace :=
    [⟨if b then 1 else 0,(28,0),[(28,8),(12,8),(12,32),(32,32)]⟩,
     ⟨if b then 0 else 1,(36,0),[(36,16),(32,16),(32,32)]⟩,
     if f.opposite=g then
       ⟨2,(36,64),[(36,56),(52,56),(52,32),(32,32)]⟩
     else ⟨if b then 3 else 2,(64,28),[(48,28),(48,32),(32,32)]⟩,
     if f.opposite=g then
       ⟨3,(28,64),[(28,48),(32,48),(32,32)]⟩
     else ⟨if b then 2 else 3,(64,36),[(56,36),(56,52),(32,52),(32,32)]⟩]
  ⟨lines.map (move f b),[dais f g],two f 0 1 ++ two g 2 3,false⟩

theorem star_ok {f g : Face} (h : f≠g) : (star f g).ok=true := by
  cases f <;> cases g <;> first | contradiction | decide
#print axioms star_ok

end Tiles.Blocks

