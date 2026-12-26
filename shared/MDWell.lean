-- SPDX-License-Identifier: MIT
import MDWords
import MDScene
/-! 安装后的局部静态不变量。中途经过的格必须属于核心。 -/
namespace MDVisit

structure Well (p : Piece) : Prop where
  source : ∀ x, x∈p.tiles.map Prod.fst ↔ x∈p.core++p.outs
  target : ∀ z, z∈p.tiles.map Prod.snd ↔ z∈p.core++p.ins
  sourceFresh : MDScene.Fresh (p.tiles.map Prod.fst)
  targetFresh : MDScene.Fresh (p.tiles.map Prod.snd)
  coreFresh : MDScene.Fresh p.core
  inFresh : MDScene.Fresh p.ins
  outFresh : MDScene.Fresh p.outs
  short : ∀ x z, (x,z)∈p.tiles → md x z≤2
  middle : ∀ x z, (x,z)∈p.tiles → ∀ y, md x y+md y z=md x z → y≠x → y≠z → y∈p.core
  inOut : ∀ x, x∈p.ins → x∉p.outs
  inCore : ∀ x, x∈p.ins → x∉p.core
  outCore : ∀ x, x∈p.outs → x∉p.core

end MDVisit
