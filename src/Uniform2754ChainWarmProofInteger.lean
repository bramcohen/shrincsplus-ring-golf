import Uniform2754ChainWarmProofFeatures
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

/-- Executable loop, with no classical finite-set eliminators. -/
def loop (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => loop f n + f n

theorem loopEq (f : ℕ → ℕ) (n : ℕ) : loop f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [loop,ih,sum_range_succ]

def raiseTicket (q d x : ℕ) := x * (1024*precision)^(q-d)

theorem raiseEq {q d : ℕ} (hd : d ≤ q) (s x : ℕ) :
    (raiseTicket q d x : ℚ) / PhysicalSum.ChainRim.PackedRow.MenuDP.factor q s = (x : ℚ) / PhysicalSum.ChainRim.PackedRow.MenuDP.factor d s := by
  rw [div_eq_div_iff (factorOk q s).ne' (factorOk d s).ne']
  unfold raiseTicket PhysicalSum.ChainRim.PackedRow.MenuDP.factor
  push_cast
  rw [show (1024*(precision:ℚ))^q = (1024*(precision:ℚ))^(q-d)*(1024*(precision:ℚ))^d by
    rw [← pow_add,Nat.sub_add_cancel hd]]
  ring

/-- Integer convolution with a single common denominator per output column. -/
def integerCell (q : ℕ) (L I R J F G : ℕ → ℕ → ℕ) (i : ℕ) :=
  loop (fun d => loop (fun h => loop (fun e => loop (fun j =>
    if i = I d h + J e j then
      (raiseTicket q d (F d h) * L d h) * (raiseTicket q e (G e j) * R e j)
    else 0) (e+1)) (q+1)) (d+1)) (q+1)

theorem integerCellEq (q s : ℕ) (L I R J F G : ℕ → ℕ → ℕ) (i : ℕ) :
    fusedCell q L I R J (fun d h => (F d h : ℚ) / PhysicalSum.ChainRim.PackedRow.MenuDP.factor d 0)
      (fun e j => (G e j : ℚ) / PhysicalSum.ChainRim.PackedRow.MenuDP.factor e s) i =
      (integerCell q L I R J F G i : ℚ) / (PhysicalSum.ChainRim.PackedRow.MenuDP.factor q 0 * PhysicalSum.ChainRim.PackedRow.MenuDP.factor q s) := by
  simp only [fusedCell,integerCell,loopEq,Nat.cast_sum,Finset.sum_div]
  iterate 4
    apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
  rename_i d hd h hh e he
  split
  · push_cast
    rw [← raiseEq (show d ≤ q by omega),← raiseEq (show e ≤ q by omega)]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  simp

theorem sharedCell (q : ℕ) (d : Fin 4) (count lim : ℕ)
    (m w : Mask) (b : Region) (s r i : ℕ) :
    |((sharedRaw.expand.P q d count m b r) * (sharedRaw.expand.T q d lim w b s r)).coeff i| =
    (integerCell q (leftWeight b r) (fun u k => (q+1)*u+(k-r))
      (rightWeight b s r) (fun e k => (q+1)*(e-s-r)+k)
      (frontRow q d count m b.high) (backRow q (lateClass w lim) w b.high s) i : ℚ) /
      (PhysicalSum.ChainRim.PackedRow.MenuDP.factor q 0 * PhysicalSum.ChainRim.PackedRow.MenuDP.factor q s) := by
  rw [terminalCell]
  simp only [sharedRaw,integerCellEq]
  exact abs_of_nonneg (div_nonneg (by positivity) (mul_nonneg (factorOk ..).le (factorOk ..).le))

#print axioms sharedCell
