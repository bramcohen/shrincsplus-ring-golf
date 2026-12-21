import Uniform2754IncompleteD1LiveLeaf
import Uniform2754IncompleteD1MakeView
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
variable {q t : ℕ} {j : Fin 44} {k : Fin 3} {z : ℕ × ℕ}
variable {u : LateCount.Full.Alive.Prefix.Frame q j.val}
variable (h : LiveFrame k j z t u) (a : TurnCase q) (c : Choice q)
variable {x x' : Ticket} {y y' : Fin q → Ticket} {b b' : Trace q j.val}

theorem LiveFrame.fixedNext (le : t ≤ j.val) (p : h.requiresMove a c x y b) :
    ∀ i ∈ busySet h.view ∪ affected c,
      FixedAt k (t+1) ((h.successor a c x b).H i) := by
  apply nextFixed (e:=h.view) (z:=a) (x:=x) (by omega) h.fixed
  intro i hi
  obtain ⟨dorm,time⟩ := (h.dormant a c p).2 i hi
  exact dorm.exposed.later time

theorem LiveFrame.sameNext (le : t ≤ j.val) (p : h.requiresMove a c x y b)
    (p' : h.requiresMove a c x' y' b') : Agreed k t x y b x' y' b' := by
  obtain ⟨_,act,wait,dates⟩ := h.paid x y b p.1.1 p.1.2.1
  obtain ⟨_,act',wait',dates'⟩ := h.paid x' y' b' p'.1.1 p'.1.2.1
  have law := h.legalMove a c p
  have law' := h.legalMove a c p'
  have site := h.site p.1.2.1.1 p'.1.2.1.1 t le_rfl
  have same := h.site p.1.2.1.1 p.1.2.1.1 t le_rfl
  exact agreeNext law law' p p' act act' wait wait' (dates.symm.trans dates') site
    (h.fixedNext a c le p)
    (childHit u.state 1 p p law same).2.1 (childHit u.state 1 p p' law' site).2.1

theorem LiveFrame.recover (p : h.requiresMove a c x y b)
    (pos : 0 < classBill k j q z b' x' y')
    (holds : LateCount.Full.Alive.Prefix.Frame.holds (t+1) (h.successor a c x b) x' y' b') :
    h.requiresMove a c x' y' b' :=
  childRecover p pos holds (h.site p.1.2.1.1 holds.1.1 t le_rfl)

#print axioms LiveFrame.sameNext
#print axioms LiveFrame.recover
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
