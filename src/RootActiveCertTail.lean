import Owners
import RootGuardCertOwner
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootPrice
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000

def inc (k : Fin 5) : ℚ :=
  (if k.val = 4 then 1 else Cert.exactMean (k.val+1)) - Cert.exactMean k.val
def approx (n : ℕ) := ∑ k : Fin 5, inc k * (if k.val+1 ≤ n then 1 else 0)
theorem checked : (∀ k, 0 ≤ inc k) ∧ (∀ n : Fin 28, Cert.exactMean n.val ≤ approx n.val) := by
  decide +kernel

def ceiling (q : ℕ) := ∑ k : Fin 5, inc k * (Rare.fast q (k.val+1) * (9/4096:ℚ)^(k.val+1))
variable (i : Fin 31) (j : Fin 512)
abbrev Tape (i : Fin 31) := Fin (load i) → Front

theorem homeCap : umean Front (fun p => if (home i p).val = j.val then 1 else 0) ≤ 9/4096 := by
  have h := Rare.allCaps i j.val
  rw [←average cut.symm,umean_prod] at h
  change umean Front (fun p => umean Guard (fun g =>
    if ownerAt (16*2^layer i) (attach p g) 14 = j.val then 1 else 0)) ≤ _ at h
  simp only [←lastVal,umean_const] at h
  exact h

theorem countEq (b : Tape i) :
    Terminal.count i b j = (Rare.hits (fun p => (home i p).val) j.val b).card := by
  unfold Terminal.count Active
  rw [Fintype.card_subtype]
  simp only [Rare.hits,Fin.ext_iff]

theorem occupancy :
    umean (Tape i) (fun b => Cert.exactMean (Terminal.count i b j)) ≤ ceiling (load i) := by
  have e (b : Tape i) : Cert.exactMean (Terminal.count i b j) ≤ approx (Terminal.count i b j) :=
    checked.2 ⟨_, Nat.lt_succ_of_le (Cert.countBound i b j)⟩
  apply (umean_mono e).trans
  unfold approx ceiling
  rw [umean_sum]
  apply sum_le_sum
  intro k _
  rw [umean_mul_left,←Rare.fastEq]
  apply mul_le_mul_of_nonneg_left _ (checked.1 k)
  simp_rw [countEq]
  exact Rare.tail _ _ _ (homeCap i j)

#print axioms occupancy
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
