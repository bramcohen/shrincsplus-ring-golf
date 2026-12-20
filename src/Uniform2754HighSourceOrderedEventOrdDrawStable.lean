import Uniform2754HighSourceOrderedEventOrdDrawEarlier
import Uniform2754HighSourceOrderedEventOrdDrawUniform

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (b : Fin 11) (H K : Ticket → Prop)

/-- A kept event may inspect the log through entry and a rank event
that is itself stable under exchanging the next word. -/
theorem free_history (hh : freeWord b H) (hk : logEvent k x H K (4*b.val)) :
    freeWord b K := by
  intro y u
  constructor
  · intro h
    apply hk.2 _ h
    exact ⟨(hh y u).mp (hk.1 _ h),
      fun t ht => (earlier_resolution k x b y u t ht).symm,
      fun t _ => (earlier_site k x b y u t).symm⟩
  intro h
  apply hk.2 _ h
  exact ⟨(hh y u).mpr (hk.1 _ h),
    fun t ht => earlier_resolution k x b y u t ht,
    fun t _ => earlier_site k x b y u t⟩

theorem history_mass (hh : freeWord b H) (hk : logEvent k x H K (4*b.val))
    (u : WordIndex b) :
    probability (fun y => K y ∧ readWord b y = u) =
      probability K / Fintype.card (WordIndex b) :=
  word_mass b K (free_history k x b H K hh hk) u

#print axioms history_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
