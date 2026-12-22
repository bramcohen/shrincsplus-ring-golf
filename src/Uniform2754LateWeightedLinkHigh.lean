import Uniform2754LateWeightedBooking

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open OrbitLimits.Suffix.AnyCut.Forest.Physical
open Link
namespace Billing

/-- Keep the same size convention as the marker review. -/
def projected (l : List High) (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  n ≤ 77 ∧ (⟨k,n,j,m.val+3,EndTable.endTicks k.val n j m.val⟩ : High) ∈ l

theorem exact_moment (k : Fin 3) (e j : ℕ) (hj : j < 44) (d : ℕ) :
    cellWeight k e j * (total (grid (e+1)) (census k (Nat.succ_pos e) hj) k (e+1) j d / 2) =
      target k (e+1) j * moments k (e+1) j d := by
  rw [moments,dif_pos ⟨Nat.succ_pos e,hj⟩]
  rfl

theorem Checked.endpoint {l : List High} (h : Checked High.valid l)
    (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (hp : ProjectedSound (projected l) target moments)
    (ho : OrderedSound (projected l) O)
    (cost : ∀ k e j m, Link.Cell k e j m → ¬ projected l k (e+1) j m →
      O k (e+1) j m ≤ (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20) :
    EndpointPriced :=
  linkSuffices (projected l) target moments O hp ho
    (h.booked _ O (fun _ _ _ _ _ s => s.2) cost)

#print axioms exact_moment
#print axioms Checked.endpoint
end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
