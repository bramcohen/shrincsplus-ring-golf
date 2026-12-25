import Alias29HtsSpec
import Alias29JointBijection
import Alias29JointOne
/- Adapted from the 2756 upper tree loop to the Alias29 signing image. -/
namespace Alias29.Images.FieldTree.Hts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside Ret)
open Alias29.Images.Tree (coefBufA coefBufB htN htHeight htDeep shallow leafIdx below_sp shl_ofNat rv64_remu_ofNat leafPos_spec)
open Alias29.Images.FieldTree.Pre (ADDR_AUTH0)
set_option maxRecDepth 6400
set_option maxHeartbeats 325000
set_option linter.unusedSimpArgs false
open Sr
open Alias29.Images.FieldTree.Pre (htCarryT ADDR_UB ubA)

def sibBl (l : Nat) : Nat := if l = 3 then 0 else htL l * (htW l - 1) + 15 + dblN l
def cyR : Nat → Nat | 0 => 90000 | n + 1 => (trCyc (2 - n) + msCyc (2 - n) + PC * mTop (2 - n)) + 290800 + cyR n
def blR : Nat → Nat | 0 => 154 | n + 1 => sibBl (3 - n) + (trBl (2 - n) + mTop (2 - n) + 1) + blR n
def HS_CYC : Nat := 785376754
def HS_BL : Nat := 5798309
theorem limits : 28 + 800 + 30 + 500 + cyR 3 + 17 ≤ HS_CYC ∧ 1 + blR 3 ≤ HS_BL := by decide +kernel
theorem price : 28 + 800 + 30 + 500 + cyR 3 + 17 = 785140421 ∧ 1 + blR 3 = 5796406 := by decide +kernel

theorem digit_lt {l : Nat} (hl : l < 4) (cr : Nat) (ans : BitVec 256) (j : Nat) :
    ((decodeHWotsTarget l cr ans).getD []).getD j 0 < htW l := by
  have lo : 0 < htW l := lt_of_lt_of_le (by decide) (htL_bd hl).2.2.1
  have hn : 0 < N_HTX l := by interval_cases l <;> decide
  have hi := (Bud.unrankWots_ok hl (Nat.mod_lt (hWotsX ans) hn)).2.1
  have bound (v : List Nat) (hv : ∀ d ∈ v, d < htW l) : v.getD j 0 < htW l := by
    by_cases hj : j < v.length
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
      exact hv _ (List.getElem_mem ..)
    · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : v.length ≤ j)] using lo
  rw [UO.decodeU]
  split_ifs <;> first | exact bound _ hi | exact bound [] (by simp)

#print axioms digit_lt
end Alias29.Images.FieldTree.Hts
