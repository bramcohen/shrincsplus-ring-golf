import HeavyNearStored2752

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

open GuardPower.Exchange PhysicalRanks
variable (l : Timeline) (N : Fin 5) (x : Core k) (u : Index k l N q)
  (i : Fin q) (t : ℕ)
variable (z : Fin 11) (b : Fin 4)

def singletonAt (w : Fin 11) : Finset (Fin q) := if w = z then {i} else ∅

theorem forced_ref (s : Source q) (c : List Arc → ℕ) (d : Fin N.val → ↥shifts)
    (S : Finset (Fin q)) (pos : 0 < priceAt s k j l c N d x S u)
    (loc : located k l N x u i (time z b)) (yes : joins k l N x u i (time z b)) :
    ∃ h : Reference q k j l (atOne z (some b)),
      Refers k j l N x (atOne z (some b)) u h ∧ h.forced = singletonAt i z := by
  apply reference_of_live s k j l c N d x _ u S _ pos
  intro a r _ _ hr ha w
  by_cases e : w = z
  · subst w
    rw [atOne,singletonAt,if_pos rfl,if_pos rfl]
    exact Meeting.one_force k a r z b i ((arrives k r l N x u i (time z b) a hr
      (ha i) (by unfold time; omega) loc).mpr yes)
  rw [atOne,singletonAt,if_neg e,if_neg e]
  exact Meeting.no_force k a r w

variable (a : Bucket q) (hr : (Reentry.draw k r).1 = x)
  (ha : (Reentry.draw k (a i)).1 = (u.1 i).1)
include hr ha in
theorem no_join (ht : t < 44) (loc : located k l N x u i t) (no : ¬joins k l N x u i t)
    (f : Setting) (o : Labels l f q) : Near k a r l f o i t := by
  refine ⟨?_,.inl ((arrives k r l N x u i t a hr ha ht loc).not.mpr no)⟩
  rw [(located_iff k r l N x u i t a hr ha ht).mp loc]
  exact off_center _ _

include hr ha in
theorem joined (loc : located k l N x u i (time z b))
    (h : Reference q k j l (atOne z (some b))) (hf : h.forced = singletonAt i z)
    (p : Orders l (atOne z (some b))) :
    Near k a r l (atOne z (some b)) (h.listing.names p) i (time z b) := by
  have hi : i ∈ h.forced z := by simp [hf,singletonAt]
  obtain ⟨w,hw⟩ := h.forced_name z p i hi
  refine compulsory_near k a r l _ _ i _ ?_ z b rfl w hw
  rw [(located_iff k r l N x u i (time z b) a hr ha (by unfold time; omega)).mp loc]
  exact off_center _ _
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.forced_ref
#print axioms MarkerTerms.NearArc.no_join
#print axioms MarkerTerms.NearArc.joined
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
