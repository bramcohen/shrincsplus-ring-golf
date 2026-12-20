import Uniform2754IncompletePrefixWindow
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

def pinPrice (a t : ℕ) (s y : Site) (z : Spot) : ℚ :=
  (wraps s.val (t+11+z.1-a) y.val : ℚ) / 2^(t+11+z.1-a)

theorem pinnedRates (a : Fin q → ℕ) (seen : ∀ i, Exposed k (a i) (u.H i))
    (early : ∀ i, a i ≤ t+11) (time : t+11+h ≤ 46) (p : Fin q → Spot → ℚ)
    (nn : ∀ i z, 0 ≤ p i z)
    (price : ∀ i, ∀ z ∈ slotsHere u.g h, ∀ x, u.H i x →
      OrbitLimits.matched u.f k (t+11) u.g z x →
      age (a i) t z ≤ p i z ∨ ∃ s : Site,
        (∀ y, u.H i y → (Event.path k y).site (a i) = s) ∧
        pinPrice (a i) t s ((Event.path k x).site (t+11+z.1)) z ≤ p i z) :
    u.Rates k t (slotsHere u.g h) p := by
  intro i z hz
  have lim := ((slotsMem _).mp hz).1
  by_cases hit : ∃ x, u.H i x ∧ OrbitLimits.matched u.f k (t+11) u.g z x
  · obtain ⟨x,hx,m⟩ := hit
    let y := (Event.path k x).site (t+11+z.1)
    refine le_trans (b:=probability (fun r => u.H i r ∧
      (Event.path k r).site (t+11+z.1) = y)) (probMono ?_) ?_
    · intro r hr
      exact ⟨hr.1,FrameOf.siteUnique (show u.f.atSite z.1 _ _ from hr.2.2.2) m.2.2⟩
    have low := early i
    rcases price i z hz x hx m with cheap|⟨s,start,fee⟩
    · exact (pointAfter (t:=t+11+z.1) (seen i) (by omega) (by omega) y).trans
        (mul_le_mul_of_nonneg_left cheap (probNN _))
    have eq : a i + (t+11+z.1-a i) = t+11+z.1 := by omega
    have bound := window (n:=t+11+z.1-a i) (seen i) (by omega) s y start
    rw [eq] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left fee (probNN _))
  have none := not_exists.mp hit
  refine le_trans ?_ (mul_nonneg (probNN _) (nn _ _))
  simp [probability,Masks.ind,none,avgConst]

#print axioms pinnedRates
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
