-- SPDX-License-Identifier: MIT
import MDVPiece
/-!
两种局部接受关系与端口调用表。false 是普通通道零，true 是晚通道一。
一项 (i,o) 指一次访问由入口 i 开始，到出口 o 截止。
-/
namespace MDVisit

def Legal (p : Piece) (calls : Word) :=
  ∃ parts, Visits p calls parts ∧ Valid p (join parts)

def Extra (p : Piece) (calls : Word) :=
  ∃ parts, Visits p calls parts ∧ Paid p (join parts)

def tapIn (guard b : Bool) : Cell :=
  if b then (1,if guard then 3 else 2) else (0,-1)
def tapOut (guard b : Bool) : Cell :=
  if b then (2,if guard then 2 else 1) else (-1,0)
def returnIn : Cell := (2,0)
def callOut : Cell := (-1,1)

def clockIn (b : Bool) : Cell := if b then (0,-1) else (-1,0)
def clockOut (b : Bool) : Cell := if b then (0,1) else (1,0)
def crossIn (b : Bool) : Cell := if b then (-1,0) else (-1,1)
def crossOut (b : Bool) : Cell := if b then (2,1) else (2,0)

def callsOf (guard b : Bool) : List Word :=
  let call := (tapIn guard b,callOut)
  let ret := (returnIn,tapOut guard b)
  let direct := (tapIn guard (!b),tapOut guard (!b))
  [[call,ret,direct],[call,direct,ret],[direct,call,ret]]

def tapWords (b : Bool) := callsOf false b
def backupWords (b : Bool) := callsOf true b
def clockWord : Word := [(clockIn false,clockOut false),(clockIn true,clockOut true)]

def crossWords : List Word :=
  let west := (crossIn false,crossOut false)
  let north := (crossIn true,crossOut true)
  [[west,north],[north,west]]

end MDVisit
