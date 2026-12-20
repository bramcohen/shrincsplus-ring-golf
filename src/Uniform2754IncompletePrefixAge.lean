import Uniform2754IncompletePrefixPrice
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

open OrbitLimits
namespace Stem
variable {u : Stem q} {h : ℕ}

def age (r t : ℕ) (z : Spot) : ℚ := 1 / 2^min 11 (t+11+z.1-r)

theorem ageRates (r : Fin q → ℕ) (seen : ∀ i, Exposed k (r i) (u.H i))
    (early : ∀ i, r i ≤ t+11) (time : t+11+h ≤ 46) (p : Fin q → Spot → ℚ)
    (nn : ∀ i z, 0 ≤ p i z)
    (price : ∀ i, ∀ z ∈ slotsHere u.g h, ∀ x, u.H i x →
      OrbitLimits.matched u.f k (t+11) u.g z x → age (r i) t z ≤ p i z) :
    u.Rates k t (slotsHere u.g h) p := by
  intro i z hz
  have lim := ((slotsMem _).mp hz).1
  by_cases hit : ∃ x, u.H i x ∧ OrbitLimits.matched u.f k (t+11) u.g z x
  · obtain ⟨x,hx,m⟩ := hit
    have e := pointAfter (seen i) (t:=t+11+z.1) (by have := early i; omega)
      (by omega) ((Event.path k x).site (t+11+z.1))
    refine le_trans (probMono ?_) (e.trans (mul_le_mul_of_nonneg_left
      (price i z hz x hx m) (probNN _)))
    intro y hy
    exact ⟨hy.1,FrameOf.siteUnique (show u.f.atSite z.1 _ _ from hy.2.2.2) m.2.2⟩
  have none := not_exists.mp hit
  refine le_trans ?_ (mul_nonneg (probNN _) (nn _ _))
  simp [probability,Masks.ind,none,avgConst]

#print axioms ageRates
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
