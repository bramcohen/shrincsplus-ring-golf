import Uniform2754LightMarkedWindows
import Uniform2754LightFirstAggregate

/-! UNTESTED. A reduced rational record may have a different denominator
from the raw sum of multiplicities times rounded first-payment fields.
Check it by one integer cross product, without reducing the fraction. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section

def firstNumerator (W : Finset Window) (count L : Window → ℕ) : ℕ :=
  ∑ w ∈ W, count w * L w

theorem firstNumerator_rat (W : Finset Window) (count L : Window → ℕ) :
    (∑ w ∈ W, ((count w : ℚ) / 2^192) * ((L w : ℚ) / 2^144)) =
      (firstNumerator W count L : ℚ) / 2^(192+144) := by
  rw [firstNumerator, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [Nat.cast_mul, div_mul_div_comm, pow_add]

theorem firstRecord_bound {q : ℕ} {L : Window → ℕ} (src : FirstSource q L) (i : Fin 3)
    (W : Finset Window) (hw : ∀ w ∈ W, domain q w) (count : Window → ℕ)
    (x : ℕ × ℕ) (pos : 0 < x.2)
    (record : firstNumerator W count L * x.2 ≤ x.1 * 2^(192+144)) :
    (∑ w ∈ W, ((count w : ℚ) / 2^192) *
      (((∑ d, fast 5 gridUnit i q d false true w : ℕ) : ℚ) / (rowUnit gridUnit q : ℕ))) ≤
      (x.1 : ℚ) / x.2 := by
  refine le_trans (first_aggregate_rat src i W hw (fun w => (count w : ℚ) / 2^192)
    (fun _ _ => by positivity)) ?_
  rw [firstNumerator_rat, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast record

#print axioms firstRecord_bound
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open scoped Classical

/-- The ordinary prefix count plus the wild count indexed by k. -/
def firstCount (D : Books) (i : Fin 3) (q e t : ℕ) (w : Window) : ℕ :=
  Reuse.prescribed D (Event.width i) q e t 6 ⟨⟨w.k,w.x,w.y,w.z⟩,w.tx,w.ty,w.tz⟩

private theorem firstSum_swap {α : Type} (A : Finset α) (c : α → ℕ)
    (f : Fin 4 → α → ℕ) (U : ℕ) :
    (∑ d : Fin 4, ((∑ s ∈ A, c s * f d s : ℕ) : ℚ) / (2^192 * U : ℕ)) =
      ∑ s ∈ A, ((c s : ℚ) / 2^192) * (((∑ d, f d s : ℕ) : ℚ) / U) := by
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [div_mul_div_comm]

private theorem firstTicket_sum (R : ℕ) (D : Books) (i : Fin 3) (q e t : ℕ) :
    (∑ d : Fin 4, finalTicket D R i q e t d 0) =
      ∑ s ∈ allMarked q, ((Reuse.prescribed D (Event.width i) q e t 6 s : ℚ) / 2^192) *
        (((∑ d, fast 5 R i q d false true (Paired.Duty.start s) : ℕ) : ℚ) /
          (rowUnit R q : ℕ)) := by
  rw [← firstSum_swap (allMarked q) (Reuse.prescribed D (Event.width i) q e t 6)
    (fun d s => fast 5 R i q d false true (Paired.Duty.start s)) (rowUnit R q)]
  refine sum_congr rfl fun d _ => ?_
  rw [finalTicket, if_neg (show (0:ℕ) ≠ 7 by decide), if_pos rfl]
  have unit : deckUnit R i q 7 = rowUnit R q := by
    rw [deckUnit, if_pos (by decide)]
  simp only [unit]

private theorem firstCount_start (D : Books) (i : Fin 3) (q e t : ℕ) (s : Marked) :
    firstCount D i q e t (Paired.Duty.start s) = Reuse.prescribed D (Event.width i) q e t 6 s := by
  rcases s with ⟨⟨_,_,_,_⟩,_,_,_⟩
  rfl

theorem firstTicket_record (D : Books) (i : Fin 3) (q e t : ℕ)
    (L : Window → ℕ) (src : FirstSource q L) (x : ℕ × ℕ) (pos : 0 < x.2)
    (record : firstNumerator ((allMarked q).image Paired.Duty.start) (firstCount D i q e t) L *
      x.2 ≤ x.1 * 2^(192+144)) :
    (∑ d : Fin 4, finalTicket D gridUnit i q e t d 0) ≤ (x.1 : ℚ) / x.2 := by
  have dom : ∀ w ∈ (allMarked q).image Paired.Duty.start, domain q w := by
    intro w hw
    obtain ⟨hv, a, b, c, hx, hy, hz⟩ := (mem_image_start q w).mp hw
    exact ⟨hv, by omega, by omega, by omega, hx, hy, hz⟩
  have bound := firstRecord_bound src i _ dom (firstCount D i q e t) x pos record
  have inj : Set.InjOn Paired.Duty.start ↑(allMarked q) := start_injective.injOn
  rw [sum_image inj] at bound
  simp only [firstCount_start] at bound
  rw [firstTicket_sum gridUnit]
  exact bound

#print axioms firstTicket_record
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
