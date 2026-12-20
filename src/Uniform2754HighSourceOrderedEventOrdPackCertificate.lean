import Uniform2754HighSourceOrderedEventOrdPackMask
import Uniform2754HighSourceOrderedEventOrdPackReuse
import Uniform2754HighSourceOrderedEventOrdPackWidth

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw

def representative (b : ℕ) := if b < 2 then b else if b < 8 then 2 else 8

theorem same_book (b : Fin 11) : Same (representative b.val) b.val := by
  fin_cases b <;> constructor <;> rfl

def Certified (a h p s m n scale R word : ℕ) : Prop :=
  ∃ w : Witness, w.h = h ∧ w.p = p ∧ w.s = s ∧
    w.Valid a ∧ w.Row a m n (slotBits (m+n)) scale R word

def Ready (k : Fin 3) (b : Fin 11) (p : Phase) (S : Res) (m n scale R word : ℕ) :=
  Certified (representative b.val) (skip k b) (phaseCode p) (code (forcedMask p S))
    m n scale R word

theorem Ready.bound {k : Fin 3} {b : Fin 11} {p : Phase} {S : Res} {m n scale R word : ℕ}
    (h : Ready k b p S m n scale R word) (hs : 15 ≤ m+n) (ht : 0 < scale)
    (fee : Fin 4 → ℚ) (j : ℕ) (hj : j ≤ 16) :
    Marker.free k b p m n fee S j ≤
      envelope (word / R^j % R) scale (multiplier p (fun _ => false) fee S) := by
  obtain ⟨w,hh,hp,hc,hv,hr⟩ := h
  have ha : w.Applies k b p S := by
    rw [Witness.Applies,hh,hp,hc]
    exact profile k b p _
  exact w.ceiling k b p S fee m n _ scale R word ((same_book b).valid w hv) ha
    ((same_book b).row w _ _ _ _ _ _ hr) hs (enough b m n) ht j hj

#print axioms Ready.bound
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
