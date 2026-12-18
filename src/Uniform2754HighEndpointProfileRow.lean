import Uniform2754HighEndpointCensusRow
/-!
CensusRow split per profile (danieljperry-c1, D1 endpoints), after primary's generator trace:
`mom[u,q,t][d] = Σ_{p ∈ grid q} mass(p) · coeff_p(d)`, the same `Profile.coeff` as Lean's.

* (a) `CensusMass` (the named claim): `census k hn hj p ≤ mass k n j p` for every profile
  `p ∈ grid n` at every projected cell.  In plain words: the generator's per-profile masses bound
  the true prefix census.
* (b) `ProfileFits` (decidable, CH28): `cellWeight · total (grid n) mass / 2 ≤ T · M_review d`
  on `d ≤ n`.

`massProfile` is the census route at every load (no `n ≤ 28`), with `census ≤ mass` as its
only hypothesis; `projectedSound_of_profiles`: (a) + (b) + loads ≤ 77 give `ProjectedSound`.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
namespace Full

/-- **The census route at any load, from published per-profile masses.** -/
theorem massProfile (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44) (mass : Profile → ℚ)
    (hc : ∀ p ∈ grid n, census k hn hj p ≤ mass p) :
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.MassBound k n j (fun d => total (grid n) mass k n j d / 2) := by
  refine ⟨_, regions k hn hj, representative k hn hj, regionCover k hn hj, fun d _ => ?_⟩
  have f := fromFunded (regions k hn hj) (representative k hn hj)
    (fun x H => leave _ (exactSnapshot (representative k hn hj x H)).keep)
    (regionLabel k hn hj) (grid n) mass
    (fun x H _ => inGrid _) (fun x H _ => (exactSnapshot _).rates) ?_ d
  · have eq : (fun x => ∑ a ∈ regions k hn hj x, (representative k hn hj x a).mass d) =
        fun x => (1/2 : ℚ) * ∑ a ∈ regions k hn hj x, (representative k hn hj x a).price d := by
      funext x
      rw [mul_sum]
      apply sum_congr rfl; intro a _
      unfold Population.mass Population.price
      ring
    rw [eq, avgTimes]
    have cap := Load.capPos k
    nlinarith [f]
  · intro p hp
    refine le_trans ?_ (hc p hp)
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro x
    apply sum_le_sum
    intro H hH
    have eq := (represents k hn hj x (mem_filter.mp hH).1).1
    rw [eq]
    exact le_rfl

theorem totalProfileNN (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44) (mass : Profile → ℚ)
    (hc : ∀ p ∈ grid n, census k hn hj p ≤ mass p) (d : ℕ) :
    0 ≤ total (grid n) mass k n j d / 2 := by
  unfold total
  exact div_nonneg (sum_nonneg fun p hp => mul_nonneg ((censusNN k hn hj p).trans (hc p hp))
    (mul_nonneg (by norm_num) (p.quoteNN ..))) (by norm_num)

#print axioms massProfile
#print axioms totalProfileNN
end Full
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical
namespace Link

open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section

/-- (a) **The named claim**: published per-profile masses bound the census at every projected
cell. -/
def CensusMass (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (mass : Fin 3 → ℕ → ℕ → Profile → ℚ) : Prop :=
  ∀ (k : Fin 3) e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → ∀ hj : j < 44,
    ∀ p ∈ _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.grid (e+1),
      _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.census
        k (Nat.succ_pos e) hj p ≤ mass k (e+1) j p

/-- (b) **The table check** (decidable once `mass`, `T`, `M` are tables). -/
def ProfileFits (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (mass : Fin 3 → ℕ → ℕ → Profile → ℚ) : Prop :=
  ∀ (k : Fin 3) e j (m : Fin 9), Cell k e j m → proj k (e+1) j m →
    ∀ d ≤ e+1, cellWeight k e j *
      (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.total
        (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.grid (e+1))
        (mass k (e+1) j) k (e+1) j d / 2) ≤ T k (e+1) j * M k (e+1) j d

theorem projectedSound_of_profiles (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (mass : Fin 3 → ℕ → ℕ → Profile → ℚ)
    (range : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → e + 1 ≤ 77)
    (a : CensusMass proj mass) (b : ProfileFits proj T M mass) :
    ProjectedSound proj T M := by
  intro k e j m hc hp
  have hj : j < 36 := by unfold Cell at hc; omega
  have hj44 : j < 44 := by omega
  have hcm := a k e j m hc hp hj44
  have fits : RowFits k e j (fun d => _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.total
        (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.grid (e+1))
        (mass k (e+1) j) k (e+1) j d / 2) (T k (e+1) j) (M k (e+1) j) :=
    fun d hd => ⟨totalProfileNN k (Nat.succ_pos e) hj44 _ hcm d, b k e j m hc hp d hd⟩
  have ms := massProfile k (Nat.succ_pos e) hj44 _ hcm
  by_cases h35 : j = 35
  · subst h35
    have hm : m.val ≤ 3 := by unfold Cell at hc; omega
    exact spanTenCell k e m hm _ _ _ ms fits
  · exact cellSound k e j m (range k e j m hc hp) (by omega) _ _ _ ms fits

#print axioms projectedSound_of_profiles
end
end Link
end Forest.Physical
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
