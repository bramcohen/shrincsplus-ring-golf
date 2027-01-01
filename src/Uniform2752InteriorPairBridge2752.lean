import Uniform2752InteriorParamIntegrated
import Uniform2752InteriorJointLedgerBuild
import Uniform2752InteriorJointStrictTerminal

/-! # Interior 75-pair ceiling table `cs75` (`6.2.3.1`) and computable `fastJointKernel` bridge

Formalizes:
* `cs75`: the exact 75-pair ceiling table from `docs/reduction/InteriorJointClosure2752.md` §4.4,
* `cs75_sum : tickSum cs75 = 2220768243`,
* `exactSum_le_of_pairBound`: `PairBound f cs75 → 257 * exactSum f ≤ 572283269120` (`6.2.3.1`),
* `fastJointKernel` and `fastJointKernel_eq : fastJointKernel = Dated.kernel (supplyOf jointLedgers)`
  eliminating the noncomputable `Dated.terminalVec` via `StrictTerminal.fastTerminalVec_eq`,
* `pairBound_of_nat`: converts one `Nat` inequality per `(k, q)` pair into `PairBound`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

def cs75Row0 : List ℕ := [2967, 51058, 551535, 3212286, 3897056, 5064699, 7022851, 11768961, 18612618, 28594227, 43254278, 60186537, 84648084, 105792250, 125578544, 145946976, 160592153, 169350537, 164986658, 119561937, 109612373, 87253211, 68062300, 59420111, 49507255]
def cs75Row1 : List ℕ := [125, 2402, 28989, 246342, 1444635, 3047211, 2919533, 2816488, 5031196, 7917636, 10388030, 14482458, 20427540, 24797455, 31502097, 38805614, 45735612, 53248078, 57546385, 46661788, 47611078, 42314120, 36457016, 35299189, 31753215]
def cs75Row2 : List ℕ := [2, 22, 258, 2170, 12729, 64359, 269060, 965926, 2612666, 3603951, 1872417, 798011, 521547, 790235, 826465, 1218044, 1532298, 1807124, 2052805, 1765689, 2010571, 1501595, 1276600, 1307753, 940252]

/-- Exact 75-pair ceiling table `cs75 k q` for `k : Fin 3` and `q ∈ [4, 28]` (`6.2.3.1`). -/
def cs75 (k : Fin 3) (q : ℕ) : ℕ :=
  if q < 4 then 0
  else match k.val with
    | 0 => cs75Row0.getD (q - 4) 0
    | 1 => cs75Row1.getD (q - 4) 0
    | _ => cs75Row2.getD (q - 4) 0

theorem cs75_sum : tickSum cs75 = 2220768243 := by
  have h : tickSum cs75 =
      ∑ k : Fin 3, ∑ i : Fin 28,
        if decide (4 ≤ i.val + 1) = true then cs75 k (i.val + 1) else 0 := by
    unfold tickSum
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hq : 4 ≤ i.val + 1 <;> simp [hq]
  rw [h]
  decide

theorem exactSum_le_tickSum {f : Kernel} {cs : Fin 3 → ℕ → ℕ} (wt : PairBound f cs) :
    exactSum f ≤ (tickSum cs : ℚ) := by
  unfold exactSum tickSum
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_
  split_ifs with hq
  · exact wt k (i.val + 1) hq i.isLt
  · exact le_rfl

/-- **6.2.3.1**: any kernel satisfying `PairBound f cs75` satisfies
`257 * exactSum f ≤ 572283269120`. -/
theorem exactSum_le_of_pairBound {f : Kernel} (wt : PairBound f cs75) :
    257 * exactSum f ≤ 572283269120 := by
  have h1 : exactSum f ≤ (tickSum cs75 : ℚ) := exactSum_le_tickSum wt
  rw [cs75_sum] at h1
  linarith only [h1]

noncomputable section

/-- Pure `Nat`/`Int`/`Bool`/`List` counterpart of `supplyOf jointLedgers k q c prev`,
using `StrictTerminal.fastTerminalVec` in place of `Dated.terminalVec`. -/
def fastJointData (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Dated.Data :=
  let R := bandRates k q c
  let l := jointLedgers k q c prev
  let base : Dated.Data :=
    { den := foldDen
      T0 := StrictTerminal.fastTerminalVec (max 1 (R.guard.getD 0 1))
      T4 := StrictTerminal.fastTerminalVec (max 1 (R.guard.getD 1 1))
      flags := fun b => (labels b).map fun f => { l.ops b f with f := f } }
  Dated.fill q c base l.menu

theorem fastJointData_eq (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) :
    fastJointData k q c prev = supplyOf jointLedgers k q c prev := by
  unfold fastJointData supplyOf Ledger.data Ledger.base Dated.fill
  have hT0 : StrictTerminal.fastTerminalVec (max 1 ((bandRates k q c).guard.getD 0 1)) =
      Dated.terminalVec (guardRate (jointLedgers k q c prev).rate 0) :=
    StrictTerminal.fastTerminalVec_eq (jointLedgers k q c prev).rate 0 _ (by
      unfold jointLedgers; rfl)
  have hT4 : StrictTerminal.fastTerminalVec (max 1 ((bandRates k q c).guard.getD 1 1)) =
      Dated.terminalVec (guardRate (jointLedgers k q c prev).rate 4) :=
    StrictTerminal.fastTerminalVec_eq (jointLedgers k q c prev).rate 4 _ (by
      unfold jointLedgers; rfl)
  dsimp only []
  rw [hT0, hT4]

/-- Computable kernel equal to `Dated.kernel (supplyOf jointLedgers)`. -/
def fastJointKernel : Kernel := fun k q c prev =>
  ((Dated.inputs k q c (fastJointData k q c prev)).roundedValue).getD 0

theorem fastJointKernel_eq : fastJointKernel = Dated.kernel (supplyOf jointLedgers) := by
  funext k q c prev
  unfold fastJointKernel Dated.kernel
  rw [fastJointData_eq]

/-- Converts a single `Nat` inequality for pair `(k, q)` into the rational `PairBound`
clause for `Dated.kernel (supplyOf jointLedgers)`. -/
theorem pairBound_of_nat (k : Fin 3) (q : ℕ) (a b : ℕ) (hb : 0 < b)
    (hw : W k q = (a : ℚ) / b)
    (hnat : a * pairY fastJointKernel k q ≤
      cs75 k q * (b * ((16 * 2 ^ k.val) ^ q * 2 ^ 200))) :
    W k q * ((pairY (Dated.kernel (supplyOf jointLedgers)) k q : ℚ) /
      ((16 * 2 ^ k.val : ℚ) ^ q * 2 ^ 200)) ≤ (cs75 k q : ℚ) := by
  rw [← fastJointKernel_eq, hw]
  have hb' : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hd : (0 : ℚ) < (16 * 2 ^ k.val : ℚ) ^ q * 2 ^ 200 := by positivity
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hb' hd)]
  exact_mod_cast hnat

#print axioms cs75_sum
#print axioms exactSum_le_tickSum
#print axioms exactSum_le_of_pairBound
#print axioms fastJointData_eq
#print axioms fastJointKernel_eq
#print axioms pairBound_of_nat
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
