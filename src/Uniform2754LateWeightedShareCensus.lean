import Uniform2754LateWeightedCensus
import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

open Contacts Finset
variable {n j : ℕ}

theorem Fast.Shared.census_sum {A : Fast.Factors} {u : ℕ}
    (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j)
    (bound : Fast.Shared A ⟨Event.width k,n,j⟩ u)
    (S : Finset Profile) (w : Profile → ℚ) (nn : ∀ i ∈ S, 0 ≤ w i)
    (C : ℚ) (ok : (A.val C).Good)
    (cap : ∀ p ∈ S, p.high + p.mid ≤ p.recent →
      w p * Load.unitCap k ≤ C * A.U.val^p.recent * A.H.val^p.high * A.Z.val^p.mid) :
    ∑ p ∈ S, w p * census k hn hj p ≤ C * ((u:ℚ)/2^256) := by
  refine le_trans ?_ (bound.apply S (fun p => w p * Load.unitCap k)
    Profile.recent Profile.high Profile.mid ?_ C ok cap Rank.rank_certificate hj)
  · apply sum_le_sum
    intro p hp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (unrounded k hn hj lo p) (nn p hp)
  · rintro ⟨a,h,z⟩ _ ⟨b,f,g⟩ _ rfl rfl rfl
    rfl

#print axioms Fast.Shared.census_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
