import Uniform2754IncompleteD1CloseParcels
import Uniform2754IncompleteD1ParcelCap
import Uniform2754IncompleteD1ParcelPrune
import Uniform2754IncompleteD1ParcelCollect

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (Below digit)
set_option Elab.async false

def paidPhase (r : Row) (t : ℕ) := if closing r t then 0 else t%4+1
def paidShift (r : Row) (t : ℕ) := if closing r t then 176 else 128
def paidBound (r : Row) (t b : ℕ) := if closing r t then 2 else 2^(12+b)

def PackedRow.ready (r : Row) (t w b : ℕ) (x : PackedRow) :=
  let s := x.state.reset r t
  decide (x.active ≤ activeLimit (t%4) ∧ x.active ≤ s.center ∧ s.center ≤ 30) &&
    _root_.Uniform2754.SideEval.Wide.guard w (maskDict (t%4) x.active).length b x.word

def PackedRow.emit (r : Row) (t w : ℕ) (x : PackedRow) :=
  let s := x.state.reset r t
  if closing r t then closedParcels r t s x.active w x.word
  else openParcels r t s x.active w x.word

theorem PackedRow.emitEq {r : Row} {t w b : ℕ} {x : PackedRow}
    (pad : b+65 ≤ w) (ok : ready r t w b x = true) (f : State → ℚ) :
    ((emit r t w x).map (Parcel.value (paidPhase r t) w f)).sum =
      (2:ℚ)^(paidShift r t) * value (t%4) w (step rankPrice r t f) x := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ha,le,cap⟩,src⟩ := ok
  dsimp only [emit,paidPhase,paidShift,value]
  cases cl : closing r t
  · exact openParcelsEq cl rankPrice f x.state x.active ha le cap (by omega) src
  exact closedParcelsEq cl f x.state x.active ha le cap pad src

theorem closedBelow {r : Row} {t w a x : ℕ} {s : State} {p : Parcel}
    (mem : p ∈ closedParcels r t s a w x) : Below w 2 p.word := by
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp mem
  split at h
  · contradiction
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  intro i
  change digit w i 1 < 2
  exact Nat.lt_succ_of_le ((Nat.mod_le _ _).trans (Nat.div_le_self _ _))

theorem PackedRow.emitBelow {r : Row} {t w b : ℕ} {x : PackedRow}
    (pad : b+65 ≤ w) (ok : ready r t w b x = true) {p : Parcel}
    (mem : p ∈ emit r t w x) : Below w (paidBound r t b) p.word := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ha,le,_⟩,src⟩ := ok
  dsimp only [emit] at mem
  unfold paidBound
  split
  next h => rw [if_pos h] at mem; exact closedBelow mem
  next h =>
    rw [if_neg h] at mem
    exact openParcelCap (Bool.eq_false_iff.mpr h) ha le (by omega) src mem

#print axioms PackedRow.emitEq
#print axioms PackedRow.emitBelow
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
