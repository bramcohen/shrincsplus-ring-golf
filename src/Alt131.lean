import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
namespace Alt131
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 500000
def ZR : ℚ := 1 + 29613885/10^13
def A : Nat := 131
def T_MSG : Nat := 108098
def K_MSG : Nat := 4002
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
def ER : Nat → Nat | 0 => 33 | 1 => 38 | _ => 44
def O1 : Nat := 39
def O3 : Nat := 135
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
def NX : Nat → Nat | 0 => 3200990800998976256042389329134010 | 1 => 3133848225165727269093951078903182 | 2 => 3200990800998976256042389329134010 | _ => 3133848225165727269093951078903182
def NS : Nat → Nat | 0 => 3175861515109864899717998550155069 | 1 => 3089883506632881413298038410816853 | 2 => 3175861515109864899717998550155069 | _ => 3089883506632881413298038410816853
def CT : Nat → Nat | 0 => 54398 | 1 => 55563 | 2 => 54398 | _ => 55563
def CR : Nat → Nat | 0 => 722081 | 1 => 898420 | 2 => 1064119 | _ => 1328099
def q : Nat → Nat | 0 => 78505 | 1 => 140290 | 2 => 78505 | _ => 140290
def mF : Nat := CR 0 + 100
def mT (l : Nat) : Nat := CR (l+1) + 100
def KH : Nat := 2^24 / A
def Z1 : Nat := 5 * deep 1 + 6 * (N 1 - deep 1)
def Z3 : Nat := 5 * deep 3 + 6 * (N 3 - deep 3)
def Z : Nat := 2^18 * Z1 * Z3
def base : Nat := O1 * O3 * 255*255*255
def Q1 : Nat := 2^W1 / base
def Q2 : Nat := 2^W2 / 255^6
def Q3 : Nat := 2^W3 / 255^6
def acc : ℚ := (2^RAW * base * 255^12 * (Q2 * K_MSG) : Nat) / 2^256
def pL (l : Nat) : ℚ := 1/2^B l + (q l / 10^7)^14
def c : ℚ := (2^59 + A : Nat) / (A * 2^179 : Nat)
end Alt131
