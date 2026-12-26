-- SPDX-License-Identifier: MIT
-- 只记录具体局面与合法单步。不限制怎样选表、预计算和查询。
import Init
namespace Coverage
def count : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n+3 => (n+3) * count (n+2)

def Many {X : Type} (ok : X → Prop) (N : Nat) : Prop :=
  ∃ f : Nat → X, (∀ i, i < N → ok (f i)) ∧
    ∀ i j, i < N → j < N → f i = f j → i = j

variable {X : Type}

inductive Path (e : X → X → Prop) : X → X → Nat → Prop where
  | stop (x : X) : Path e x x 0
  | step {x y z : X} {k : Nat} : e x y → Path e y z k → Path e x z (k+1)

def Degree (e : X → X → Prop) (d : Nat) : Prop :=
  ∀ x, ∃ l : List X, l.length ≤ d ∧ ∀ y, y ∈ l ↔ e x y

def Sym (e : X → X → Prop) : Prop := ∀ x y, e x y → e y x

def Covers (ok : X → Prop) (e : X → X → Prop) (hubs : List X) (r : Nat) : Prop :=
  ∀ x, ok x → ∃ h, h ∈ hubs ∧ ∃ k, k ≤ r ∧ Path e h x k

-- 子树第一步不立即返回，因此最多 d−1 个方向。
def branch (d : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => 1 + (d-1)*branch d r
def cap (d : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => 1 + d*branch d r

end Coverage
