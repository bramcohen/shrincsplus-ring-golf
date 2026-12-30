import HeavyExitSite2752
import HeavyExitBudget2752
import HeavyStagePeak2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open Donor Uniform2752InteriorBandRates

variable (a : Bucket q)

def released (b : Fin 9) : Finset (Fin q) :=
  (range 4).biUnion fun i => centers k a r b i \ centers k a r b (i+1)

theorem released_limit {e : ℕ} (bound : peak k a r (survivors k a r) ≤ e) :
    InteriorFold.Bands.adjusted k (fun b => (released k r a b).card) ≤ e := by
  apply InteriorFold.Bands.adjusted_le.mpr
  intro b
  have c : (released k r a b).card ≤ departures k a r b := card_biUnion_le
  have h := (peak_le k a r _ _).mp bound b
  rw [adjusted_eq] at h
  unfold InteriorFold.Bands.extra
  simp only [Fin.ext_iff,Fin.val_zero]
  omega

theorem released_mem (l : Fin q) (t : ℕ)
    (eq : (Event.path k (a l)).site t = (Event.path k r).site t)
    (ne : (Event.path k (a l)).site (t+1) ≠ (Event.path k r).site (t+1))
    (b : Fin 9) (hb : t / 4 = b.val) : l ∈ released k r a b := by
  refine mem_biUnion.mpr ⟨t%4,mem_range.mpr (by omega),mem_sdiff.mpr ⟨?_,?_⟩⟩
  · apply mem_filter.mpr
    exact ⟨mem_univ _,by rw [show 4*b.val+t%4 = t by omega]; exact eq⟩
  intro h
  apply ne
  have out := (mem_filter.mp h).2
  rw [show 4*b.val+(t%4+1) = t+1 by omega] at out
  exact out

theorem central_budget (I : Inputs) (width : I.u = 16 ↔ k = 0)
    (bound : peak k a r (survivors k a r) ≤ I.e)
    (s dst : ℕ) (z : Bool) (hs : s ≤ 45) (guard : z = true → s = 44)
    (dest : if z then distant (Event.path k r) s dst else normalTarget (Event.path k r) s dst)
    (cost : Fin q → ℚ) (actual : ∀ l, cost l ≠ 0 → ∃ t : ℕ,
      (Event.path k (a l)).site t = (Event.path k r).site t ∧
      (Event.path k (a l)).site (t+1) ≠ (Event.path k r).site (t+1) ∧
      cost l = (Leg.mk (t+1) s ((Event.path k (a l)).site (t+1)).val dst).delta) :
    ∑ l, cost l ≤ (extra I s z : ℚ) / 2048 := by
  refine release_budget _ I k width (released k r a) (released_limit k r a bound)
    s dst z hs guard dest cost ?_
  intro l h
  obtain ⟨t,eq,ne,v⟩ := actual l h
  exact ⟨t,_,central_release _ _ t s dst eq,v,released_mem k r a l t eq ne⟩
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.released_limit
#print axioms MarkerTerms.NearArc.released_mem
#print axioms MarkerTerms.NearArc.central_budget
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
