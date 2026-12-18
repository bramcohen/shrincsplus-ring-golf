import Alias29ColumnFamilyRanks
import Alias29ColumnFamilySource
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
def ranks (l : Nat) := (Finset.range (N_HTX l)).filter fun r => skipOK l (unrankWots l r) = true
theorem sizes : ∀ l < 4, N_HTX l = Alt131.NX l ∧ Pre.htCarryT l = Alt131.CT l ∧ 0 < Pre.htCarryT l := by decide +kernel
def test (i l : Nat) (hl : l ≤ 3) (he : layer i = l) (n : Nat) : Check i where
  t := n % Pre.htCarryT l
  s := ranks l
  low := by rw [he,← (sizes l (Nat.lt_succ_of_le hl)).2.1]; exact Nat.mod_lt _ (sizes l (Nat.lt_succ_of_le hl)).2.2
  range r hr := by rw [he,← (sizes l (Nat.lt_succ_of_le hl)).1];exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  size := by rw [he];exact Bud.ranks_skip (Nat.lt_succ_of_le hl)

theorem ok_iff {l : Nat} (hl : l ≤ 3) (t : Nat) (v : Ans) :
    (accU (skipOK l) l t).ok v = true ↔ gate l t (ranks l) v = true := by
  have nz : 0 < N_HTX l := by unfold N_HTX;split <;> decide
  simp only [accU,decodeHWotsTarget,decodeHWots,Bud.hWotsX_eq,gate,allowed,
    ← (sizes l (Nat.lt_succ_of_le hl)).1,← (sizes l (Nat.lt_succ_of_le hl)).2.1,show Alt131.KH = K_HIT_144 from by decide,
    decide_eq_true_eq,ranks,Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ nz,true_and]
  split_ifs <;> simp_all <;> split <;> simp_all
theorem refused_iff {i l : Nat} (hl : l ≤ 3) (he : layer i = l) (t : Nat) (v : Ans) :
    (accU (skipOK l) l t).bad v = true ↔ offer i t v = true ∧ gate l t (ranks l) v ≠ true := by
  have nz : 0 < N_HTX l := by unfold N_HTX;split <;> decide
  simp only [accU,decodeHWotsTarget,decodeHWots,Bud.hWotsX_eq,offer,he,gate,allowed,
    ← (sizes l (Nat.lt_succ_of_le hl)).1,← (sizes l (Nat.lt_succ_of_le hl)).2.1,show Alt131.KH = K_HIT_144 from by decide,
    decide_eq_true_eq,ranks,Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ nz,true_and]
  split_ifs <;> simp_all <;> split <;> simp_all
#print axioms test
#print axioms refused_iff
end
end Alias29.Shortage.Keys.Family
