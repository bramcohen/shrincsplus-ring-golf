import Uniform2754IncompletePrefixWords
import Uniform2754IncompletePrefixResidues
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem
variable {n a : ℕ} {H P : Ticket → Prop}

theorem wordPrice (seen : Exposed k a H) (time : a+n ≤ 46) (W : Finset (Bits n))
    (hit : ∀ x, H x → P x → Reentry.read (Event.path k x) a n ∈ W) :
    probability (fun x => H x ∧ P x) ≤ probability H * ((W.card : ℚ)/2^n) := by
  have count := wordCount seen time W hit
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  have eg (x : Ticket) : Masks.ind (H x ∧ P x) =
      if H x ∧ P x then (1:ℚ) else 0 := by
    unfold Masks.ind
    split_ifs <;> rfl
  simp only [probability,avg,eg]
  unfold Masks.ind
  rw [←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
  simp only [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast count

theorem window (seen : Exposed k a H) (time : a+n ≤ 46) (s y : Site)
    (start : ∀ x, H x → (Event.path k x).site a = s) :
    probability (fun x => H x ∧ (Event.path k x).site (a+n) = y) ≤
      probability H * ((wraps s.val n y.val : ℚ)/2^n) := by
  refine le_trans (wordPrice seen time (Reentry.fiber s.val n y.val) ?_)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by exact_mod_cast residues s.val n y.val) (by positivity)) (probNN _))
  intro x hx hy
  have e := Reentry.position (Event.path k x) a n
  rw [hy,start x hx] at e
  exact mem_filter.mpr ⟨mem_univ _,e.symm⟩

#print axioms window
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
