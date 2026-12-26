-- 任意靠近微箱基准点的跳跃都可以使用该微箱的两个固定备用格。
import sparse.FrameNear
namespace Rated
open SlideCore SharedGrid SlideNet
variable {n N k b R s i j t u x y a d z : Nat} {p q r m U V : Cell}
  {safe : Cell → Prop}

def ReservePair (n : Nat) (safe : Cell → Prop) (m : Cell) (d : Nat) :=
  ∃ U V, inside n U ∧ inside n V ∧ U≠V ∧ ¬safe U ∧ ¬safe V ∧
    dist m U≤d ∧ dist m V≤d

theorem cover_aux3 (hn : 5≤n) (pv : inside n p) (qv : inside n q) (rv : inside n r)
    (d2 : 2≤d) (pd : dist m p≤d) (qd : dist m q≤d) (rd : dist m r≤d)
    (res : ReservePair n safe m d) (fee : 4*d+2≤z) : Aux3 n safe p q r z := by
  obtain ⟨U,V,u,v,uv,nu,nv,lu,lv⟩ := res
  by_cases fits : 2*d+1≤n
  · exact ⟨_,_,_,U,V,frame_fits d2 fits m,by omega,frame_in fits pv pd,
      frame_in fits qv qd,frame_in fits rv rd,frame_in fits u lu,frame_in fits v lv,nu,nv,uv⟩
  have ok (x : Cell) (valid : inside n x) : within (0,0) n n x := by
    simp only [within,Nat.zero_add]
    exact ⟨Nat.zero_le _,valid.1,Nat.zero_le _,valid.2⟩
  exact ⟨(0,0),n,n,U,V,⟨hn,hn,by simp,by simp⟩,by omega,ok _ pv,ok _ qv,ok _ rv,ok _ u,ok _ v,nu,nv,uv⟩

theorem pair_aux (a : Aux3 n safe p q r z) : Aux n safe q r z := by
  obtain ⟨o,h,w,u,v,fit,cost,_,rest⟩ := a
  exact ⟨o,h,w,u,v,fit,cost,rest⟩

theorem Mesh.large (l : Mesh k b R s) (bound : k*b<n) : 5≤n := by
  have a := Nat.mul_le_mul_right b l.rows
  rw [Nat.one_mul] at a
  have := l.depth
  omega

theorem Mesh.hold (l : Mesh k b R s) (bound : k*b<n)
    (tx : traces k b R s x) (ty : traces k b R s y) :
    let safe := clearSquare k b R s
    inside n (x+1,y+1) ∧ inside n (x+1,y+2) ∧
    (x+1,y+1)≠(x+1,y+2) ∧ ¬safe (x+1,y+1) ∧ ¬safe (x+1,y+2) := by
  have := (l.trace tx).1
  have := (l.trace ty).1
  have a : guard k b R s (x+1) := ⟨x,tx,by omega,by omega⟩
  have c : guard k b R s (y+1) := ⟨y,ty,by omega,by omega⟩
  have f : guard k b R s (y+2) := ⟨y,ty,by omega,by omega⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,fun h => h ⟨a,c⟩,fun h => h ⟨a,f⟩⟩ <;> simp only [ne_eq,Prod.mk.injEq] <;>omega

theorem Mesh.pair (l : Mesh k b R s) (bound : k*b<n)
    (a : inside k U) (c : inside R V) (price : 19≤d) :
    ReservePair n (clearSquare k b R s) (cornerAt b s U V) d := by
  let x := block b U.1 (peg s V.1 0)
  let y := block b U.2 (peg s V.2 0)
  have tx : traces k b R s x := ⟨_,_,_,a.1,c.1,by decide,rfl⟩
  have ty : traces k b R s y := ⟨_,_,_,a.2,c.2,by decide,rfl⟩
  obtain ⟨u,v,uv,nu,nv⟩ := l.hold bound tx ty
  refine ⟨_,_,u,v,uv,nu,nv,?_,?_⟩ <;> simp only [x,y,dist,cornerAt,block,peg] <;>omega

theorem Mesh.jump (l : Mesh k b R s) (bound : k*b<n)
    (tx : traces k b R s (x+1)) (ty : traces k b R s y) :
    Aux n (clearSquare k b R s) (x,y) (x+2,y) 10 := by
  obtain ⟨_,_,uv,nu,nv⟩ := l.hold bound tx ty
  have i := (l.trace tx).1
  have j := (l.trace ty).1
  refine ⟨(x,y),5,5,_,_,?_,by decide,?_,?_,?_,?_,nu,nv,uv⟩ <;>
    simp only [fits,within] <;>omega

theorem Mesh.bend (l : Mesh k b R s) (bound : k*b<n)
    (a : inside k U) (c : inside R V) (pv : inside n p) (qv : inside n q)
    (pd : dist (cornerAt b s U V) p≤d) (qd : dist (cornerAt b s U V) q≤d)
    (price : 19≤d) (fee : 4*d+2≤z) : Aux n (clearSquare k b R s) p q z :=
  pair_aux (cover_aux3 (l.large bound) pv pv qv (by omega) pd pd qd
    (l.pair bound a c price) fee)

#print axioms Mesh.jump
#print axioms Mesh.bend
end Rated
