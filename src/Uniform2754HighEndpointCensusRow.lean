import Uniform2754HighEndpointSpanTen
import Uniform2754HighEndpointProjected
/-!
The last projected-side link as one named Prop (danieljperry-c1, D1 endpoints).

`massCensus`: `MassBound` is a theorem, with the census row
`Mc d = total (grid n) (census k hn hj) k n j d / 2` (the census route of
`Projected.measuredOn`: regions, representatives, exact snapshots; `price = 2 · mass`).

`CensusRow proj T M`: at every projected cell and degree `d ≤ e+1`,
`cellWeight · Mc d ≤ T · M d`.  This is the one statement left on the projected side; in plain
words, the review's moment row (archive degree moments × targets) bounds the true prefix census
of the endpoint's populations, profile by profile, weighted by the profile quotes.

`projectedSound_of_census`: `CensusRow` (and loads ≤ 77) gives `ProjectedSound`.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
namespace Full

/-- The census row: half the census `total` (the population `price` carries a factor 2). -/
def censusRow (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44) (d : ℕ) : ℚ :=
  total (grid n) (census k hn hj) k n j d / 2

theorem censusRowNN (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44) (d : ℕ) :
    0 ≤ censusRow k hn hj d := by
  unfold censusRow total
  exact div_nonneg (sum_nonneg fun p _ => mul_nonneg (censusNN k hn hj p)
    (mul_nonneg (by norm_num) (p.quoteNN ..))) (by norm_num)

/-- **MassBound is structural**: the census route covers the prior and bounds its mass. -/
theorem massCensus (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44) :
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.MassBound k n j (censusRow k hn hj) := by
  refine ⟨_, regions k hn hj, representative k hn hj, regionCover k hn hj, fun d _ => ?_⟩
  have f := fromFunded (regions k hn hj) (representative k hn hj)
    (fun x H => leave _ (exactSnapshot (representative k hn hj x H)).keep)
    (regionLabel k hn hj) (grid n) (census k hn hj)
    (fun x H _ => inGrid _) (fun x H _ => (exactSnapshot _).rates) ?_ d
  · have eq : (fun x => ∑ a ∈ regions k hn hj x, (representative k hn hj x a).mass d) =
        fun x => (1/2 : ℚ) * ∑ a ∈ regions k hn hj x, (representative k hn hj x a).price d := by
      funext x
      rw [mul_sum]
      apply sum_congr rfl; intro a _
      unfold Population.mass Population.price
      ring
    rw [eq, avgTimes]
    unfold censusRow
    have cap := Load.capPos k
    nlinarith [f]
  · intro p hp
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro x
    apply sum_le_sum
    intro H hH
    have eq := (represents k hn hj x (mem_filter.mp hH).1).1
    rw [eq]
    exact le_rfl

#print axioms censusRowNN
#print axioms massCensus
end Full
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical
namespace Link

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- **The one named link of the projected side.** -/
def CensusRow (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (k : Fin 3) e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → ∀ hj : j < 44,
    ∀ d ≤ e+1, cellWeight k e j * censusRow k (Nat.succ_pos e) hj d ≤ T k (e+1) j * M k (e+1) j d

theorem projectedSound_of_census (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (range : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → e + 1 ≤ 77)
    (row : CensusRow proj T M) :
    ProjectedSound proj T M := by
  intro k e j m hc hp
  have hj : j < 36 := by unfold Cell at hc; omega
  have hj44 : j < 44 := by omega
  have fits : RowFits k e j (censusRow k (Nat.succ_pos e) hj44) (T k (e+1) j) (M k (e+1) j) :=
    fun d hd => ⟨censusRowNN k _ hj44 d, row k e j m hc hp hj44 d hd⟩
  have mass := massCensus k (Nat.succ_pos e) hj44
  by_cases h35 : j = 35
  · subst h35
    have hm : m.val ≤ 3 := by unfold Cell at hc; omega
    exact spanTenCell k e m hm _ _ _ mass fits
  · exact cellSound k e j m (range k e j m hc hp) (by omega) _ _ _ mass fits

#print axioms projectedSound_of_census
end
end Link
end Forest.Physical
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
