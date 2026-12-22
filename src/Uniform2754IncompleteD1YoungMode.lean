import Uniform2754IncompleteD1YoungActive

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem youngIdle (n : ℕ) (f : Move → ℚ) (next d w : ℕ) (p : Bool) (c : Check) :
    takeFee f (restoreSlots n ⟨next,false,0,p,c,w,d,false⟩) =
      takeFee f ⟨next,false,0,p,c,w,d,false⟩ := by
  rw [feeRestore]
  simp

theorem youngModeEq {t : ℕ} (ht : t < 8) (r : Row) (s : State) (i mode : ℕ)
    (f : Move → ℚ) :
    ((moves r t s i 1 mode).map (takeFee f)).sum =
      (((youngMode r t s i mode).map (restoreSlots (s.slots r true))).map (takeFee f)).sum := by
  simp only [moves,youngMode,one_mul,List.flatMap_cons,List.flatMap_nil,youngOld ht,
    List.nil_append,List.append_nil]
  split
  · split <;> simp only [List.map_cons,List.map_nil,youngIdle]
  rw [List.map_append,List.map_append,List.map_append,List.sum_append,List.sum_append,
    youngActive ht]
  split <;> simp only [List.map_cons,List.map_nil,youngIdle]

theorem youngMovesEq {t : ℕ} (ht : t < 8) (r : Row) (s : State) (i : ℕ)
    (f : Move → ℚ) :
    ((uniformMoves r t s i).map (takeFee f)).sum =
      (((youngMoves r t s i).map (restoreSlots (s.slots r true))).map (takeFee f)).sum := by
  simp only [uniformMoves,youngMoves,List.map_flatMap]
  generalize List.range (if s.pending then 3 else 1) = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.sum_append,List.sum_append,ih,youngModeEq ht]

#print axioms youngMovesEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
