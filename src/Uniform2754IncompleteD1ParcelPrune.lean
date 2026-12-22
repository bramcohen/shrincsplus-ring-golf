import Uniform2754IncompleteD1ParcelBatch

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def keepParcel (p : Parcel) := p.factor != 0 && p.word != 0

theorem discardZero (phase w : ℕ) (f : State → ℚ) (p : Parcel) (skip : keepParcel p = false) :
    Parcel.value phase w f p = 0 := by
  simp [keepParcel] at skip
  by_cases h : p.factor = 0
  · simp [Parcel.value,h]
  have z : p.word = 0 := skip h
  simp [Parcel.value,rowValue,z]

theorem keepSum (phase w : ℕ) (f : State → ℚ) (xs : List Parcel) :
    ((xs.filter keepParcel).map (Parcel.value phase w f)).sum =
      (xs.map (Parcel.value phase w f)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases hp : keepParcel p
    · simp [hp,discardZero phase w f p hp,ih]
    simp [hp,ih]

#print axioms keepSum
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
