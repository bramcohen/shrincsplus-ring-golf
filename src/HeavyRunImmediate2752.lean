import HeavyRunOrigin2752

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

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (W : Book X) (k : Fin 3) (l : Timeline) (N : Fin 5) (x : Core k)
  (f free : Setting) (B : Finset (Index k l N q))
  (h : ↥B → Reference q k W.layout.first.val l f) (T : Finset (↥B × Orders l f))
  (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))

variable (b : X → ℚ) (R : Finset X) (near : Bool)

open Paid.Recovery
open Paid.Carry
open Visits
variable (A : Finset X) {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
  (u : Log.Budget W.allowedEdge b W.edge R A (J.image names))
  (tested : (Fin m → Fin q) → Fin q → Bool)
  (release : ↥T → Fin m → ℕ) (start : ↥T → Fin q → ℕ)
namespace Run
open NearArc Target
variable (trial : Trials (Fin q)) (i : Fin q) (r : ℕ) (I : Uniform2752InteriorBandRates.Inputs)

def atSource :=
  (Event.path k ((unpack q trial).1 i)).site r =
    source ((Event.path k (unpack q trial).2).site r) (Event.turn (unpack q trial).2 r)

theorem immediate_pay (src : atSource k trial i r) (age : ℕ)
    (date : r = I.j+1+age) (limit : age ≤ if I.triple then 1 else 5)
    (dst : BandSites.Site)
    (recv : Ledger.receives (Event.path k (unpack q trial).2) dst)
    (fee : ℚ) (pay : nearCap I.triple (decide (dst.role = .guard))
      (dst.role.date-I.j) / 2048 ≤ fee) :
    Immediate k trial i dst.role.date dst.point.val (r+1) fee := by
  intro off
  have out : (unpack q trial).1 i ∉ arrival k (unpack q trial).2 r :=
    fun h => off (mem_filter.mp h).2.2
  have ne := mt (enters k _ _ _ src).mpr out
  have bit : Event.turn ((unpack q trial).1 i) r = Event.turn (unpack q trial).2 r := by
    cases h : Event.turn (unpack q trial).2 r <;>
      cases g : Event.turn ((unpack q trial).1 i) r <;> simp [h,g] at ne ⊢
  have adj := near_release (Event.path k (unpack q trial).2)
    (Event.path k ((unpack q trial).1 i)) r dst.role.date dst.point.val src bit
  refine ⟨adj,le_trans ?_ pay⟩
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 2048)).mpr
  subst r
  exact near_cost I.j _ age _ _ _ I.triple (decide (dst.role = .guard)) limit adj
    (by simpa only [Ledger.receives,decide_eq_true_eq] using recv)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.immediate_pay
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
