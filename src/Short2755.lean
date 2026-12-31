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
def A : Nat := 130
def K_MSG : Nat := 4002
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def L : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
def O1 : Nat := 39
def O3 : Nat := 135
def RAW : Nat := 81
def W2 : Nat := 62
def V : Nat → Nat | 0 => 441 | 1 => 397 | 2 => 441 | _ => 397
def q : Nat → Nat | 0 => 73541 | 1 => 139025 | 2 => 73541 | _ => 139025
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
def ws : List (Nat × Nat × Nat × Nat) := [(394675, 1, 11243, 1609060154152), (748889, 3, 3270, 1148367941360), (802447, 3, 7019, 1345745649753), (813282, 3, 7777, 1389600723358), (603641, 2, 9486, 1493792222807), (955770, 4, 1367, 1059537800349), (606391, 2, 9679, 1506039153653), (154, 0, 11, 1000465478114), (718725, 3, 1158, 1050210635421), (1570849, 6, 11654, 1637283001796), (1992642, 8, 8410, 1427316879575), (2011209, 8, 9710, 1508015614872), (1128, 0, 79, 1003347792755), (939, 0, 66, 1002796120742), (1128, 0, 79, 1003347792755), (887840, 3, 12996, 1732929412861)]
def ab : List Nat := [11795309208638, 457453, 1251507002030602, 8930194862369, 96925067116]
def c : ℚ := (2^59 + A : Nat) / (A * 2^179 : Nat)
def z (i : Nat) : ℚ := let x := ws.getD i (0,0,0,0); (x.2.2.2 : ℚ) / 10^12 * 2^x.2.1
def k (i : Nat) : ℚ := ab.getD i 0 / 10^10
end Short2755
