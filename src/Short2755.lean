import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
namespace Short2755
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 500000
def slot : Nat → Nat | 0 => 25 | 1 => 30 | _ => 36
def K_MSG : Nat := 4002
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def O1 : Nat := 39
def O3 : Nat := 135
def RAW : Nat := 81
def W2 : Nat := 62
def Z1 : Nat := 5 * deep 1 + 6 * (N 1 - deep 1)
def Z3 : Nat := 5 * deep 3 + 6 * (N 3 - deep 3)
def Z : Nat := 2^18 * Z1 * Z3
def npos : Nat → Nat
 | 0 => 2^18 * (deep 1 * deep 3)
 | 1 => 2^18 * (deep 1 * (N 3 - deep 3) + (N 1 - deep 1) * deep 3)
 | _ => 2^18 * ((N 1 - deep 1) * (N 3 - deep 3))
def base : Nat := O1 * O3 * 255*255*255
def Q2 : Nat := 2^W2 / 255^6
def acc : ℚ := (2^RAW * base * 255^12 * (Q2 * K_MSG) : Nat) / 2^256
end Short2755
