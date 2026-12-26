-- SPDX-License-Identifier: MIT
-- 任意满足赋值写入验证器，接受的两位方向编码按原样读回。
import MDFNamedMarkers
namespace MDBudget.Named
open MDFlow MDJoin PriorityBoard Match
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000

def word {I J : Type} [DecidableEq I] [DecidableEq J] (f : Short.CNF I J) (b : Bool)
    (x : I → Bool) : List Arrow.Dir :=
  if b then FromShort.more f x else FromShort.run f x

def binary (ds : List Arrow.Dir) := ds.map Test.bits

theorem encode_decode (v : List (Bool × Bool)) : binary (v.map Test.symbol)=v := by
  simp [binary,List.map_map,Function.comp_def,Test.symbol_ok]

theorem decode_encode (ds : List Arrow.Dir) : (binary ds).map Test.symbol=ds := by
  simp [binary,List.map_map,Function.comp_def,Test.bits_ok]

theorem sends {I J : Type} [DecidableEq I] [DecidableEq J] (f : Short.CNF I J) (b : Bool)
    (x : I → Bool) (a : f.Satisfied x) :
    let p := (FromShort.showGrid b (FromShort.encode f) (FromShort.valid f)).val
    (witness b p (binary (word f b x))).val=true := by
  have e := (FromShort.display f b).1
  dsimp only
  rw [e]
  cases b
  · have d : false≠true := by decide
    rw [if_neg d,witness,if_neg d,word,if_neg d]
    dsimp only [puzzle]
    rw [accepted_word,decode_encode]
    exact ((FromShort.inverse f).1 x a).1
  rw [if_pos rfl,witness,if_pos rfl,word,if_pos rfl]
  dsimp only [puzzle]
  have t := bonus_count f.triple
  have k := ((FromShort.other f).1 x a).1
  have m : strict (box (Extra.add f.triple)) (known f.triple) := ⟨t.1.1,t.2.1⟩
  have p := (Raster.check_valid (solid (box (Extra.add f.triple))) (packed (Extra.add f.triple))
    none (known f.triple)).1.mpr m
  rw [Raster.other_val,accepted_word,decode_encode]
  exact ⟨p,(prices _ (path _ m)).mp k.1,k.2⟩

theorem one_to_one {I J : Type} [DecidableEq I] [DecidableEq J] (f : Short.CNF I J)
    (b : Bool) (x y : I → Bool) (p : f.Satisfied x) (q : f.Satisfied y)
    (eq : word f b x=word f b y) : x=y := by
  cases b
  · have a := ((FromShort.inverse f).1 x p).2
    have c := ((FromShort.inverse f).1 y q).2
    exact a.symm.trans ((congrArg (FromShort.undo f) eq).trans c)
  have a := ((FromShort.other f).1 x p).2
  have c := ((FromShort.other f).1 y q).2
  exact Option.some.inj (a.symm.trans ((congrArg (FromShort.extract f) eq).trans c))

#print axioms sends
#print axioms one_to_one
end MDBudget.Named
