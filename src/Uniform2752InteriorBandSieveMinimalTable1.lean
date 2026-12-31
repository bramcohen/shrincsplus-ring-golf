import MinimalReplay2752

/-! The exact `minimal()` counts with last age `z1 = 1`, as sparse tables
`(m·129 + g, count)` per first age and least age, and the check that they
pack to the dense root numbers. -/

namespace Uniform2752InteriorBandSieveMinimalTable1
open Uniform2752InteriorBandSieveMinimal Uniform2752InteriorBandSieveMinimalSparse
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
private def computed : List (List (Nat × Nat)) := (eval% replayMinimal 1)

def t00 : List (Nat × Nat) := computed.getD 0 []
def t01 : List (Nat × Nat) := computed.getD 1 []
def t02 : List (Nat × Nat) := computed.getD 2 []
def t10 : List (Nat × Nat) := computed.getD 3 []
def t11 : List (Nat × Nat) := computed.getD 4 []
def t12 : List (Nat × Nat) := computed.getD 5 []
def t20 : List (Nat × Nat) := computed.getD 6 []
def t21 : List (Nat × Nat) := computed.getD 7 []
def t22 : List (Nat × Nat) := computed.getD 8 []
def t30 : List (Nat × Nat) := computed.getD 9 []
def t31 : List (Nat × Nat) := computed.getD 10 []
def t32 : List (Nat × Nat) := computed.getD 11 []
def t40 : List (Nat × Nat) := computed.getD 12 []
def t41 : List (Nat × Nat) := computed.getD 13 []
def t42 : List (Nat × Nat) := computed.getD 14 []
def t50 : List (Nat × Nat) := computed.getD 15 []
def t51 : List (Nat × Nat) := computed.getD 16 []
def t52 : List (Nat × Nat) := computed.getD 17 []
def t60 : List (Nat × Nat) := computed.getD 18 []
def t61 : List (Nat × Nat) := computed.getD 19 []
def t62 : List (Nat × Nat) := computed.getD 20 []

def tab : Nat → Nat → List (Nat × Nat)
  | 0, 0 => t00
  | 0, 1 => t01
  | 0, 2 => t02
  | 1, 0 => t10
  | 1, 1 => t11
  | 1, 2 => t12
  | 2, 0 => t20
  | 2, 1 => t21
  | 2, 2 => t22
  | 3, 0 => t30
  | 3, 1 => t31
  | 3, 2 => t32
  | 4, 0 => t40
  | 4, 1 => t41
  | 4, 2 => t42
  | 5, 0 => t50
  | 5, 1 => t51
  | 5, 2 => t52
  | 6, 0 => t60
  | 6, 1 => t61
  | 6, 2 => t62
  | _, _ => []

theorem tab_ok : ∀ a1 < 7, ∀ e < 3, WF 100000 (tab a1 e) = true ∧ pick e (rootTri 1 a1) = encT (tab a1 e) := by
  decide +kernel

#print axioms tab_ok
end Uniform2752InteriorBandSieveMinimalTable1
