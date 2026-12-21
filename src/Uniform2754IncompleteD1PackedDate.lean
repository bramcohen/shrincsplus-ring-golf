import Uniform2754IncompleteD1PackedMove

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def dateParcels (r : Row) (t w : ℕ) (xs : List PackedRow) :=
  (xs.flatMap (PackedRow.emit r t w)).filter keepParcel

def dateReady (r : Row) (t w b : ℕ) (xs : List PackedRow) :=
  let s := paidShift r t
  decide (b+65 ≤ w ∧ s ≤ w) &&
    xs.all (PackedRow.ready r t w b) &&
    (groupParcels (dateParcels r t w xs)).all (groupOK (w-s) s (paidBound r t b))

def dateRows (r : Row) (t w : ℕ) (xs : List PackedRow) :=
  let s := paidShift r t
  collectRows (paidPhase r t) w (w-s) s (dateParcels r t w xs)

def dateValue (phase w : ℕ) (f : State → ℚ) (xs : List PackedRow) :=
  (xs.map (PackedRow.value phase w f)).sum

theorem dateParcelsEq {r : Row} {t w b : ℕ} {xs : List PackedRow}
    (pad : b+65 ≤ w) (ok : xs.all (PackedRow.ready r t w b) = true) (f : State → ℚ) :
    ((dateParcels r t w xs).map (Parcel.value (paidPhase r t) w f)).sum =
      (2:ℚ)^(paidShift r t) * dateValue (t%4) w (step rankPrice r t f) xs := by
  rw [dateParcels,keepSum,dateValue]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.flatMap_cons,List.map_append,List.sum_append,PackedRow.emitEq pad ok.1,
      ih ok.2,List.map_cons,List.sum_cons,mul_add]

theorem dateRowsLe {r : Row} {t w b : ℕ} {xs : List PackedRow}
    (ok : dateReady r t w b xs = true) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    dateValue (t%4) w (step rankPrice r t f) xs ≤
      dateValue (paidPhase r t) w f (dateRows r t w xs) := by
  simp only [dateReady,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pad,fit⟩,ready⟩,groups⟩ := ok
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℚ)^(paidShift r t))
  rw [←dateParcelsEq pad ready]
  refine collectLe (by omega) (by omega) _ f nn _ ?_ groups
  intro p hp
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  exact PackedRow.emitBelow pad (List.all_eq_true.mp ready x hx) mem

#print axioms dateRowsLe
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
