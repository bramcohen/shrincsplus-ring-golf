import Uniform2754IncompleteD1QuietTarget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def jumpGroup (r : Row) := if r.start = 0 then 7 else 0

def jumpState (r : Row) (c k b : ℕ) (xs : List ℕ) : State :=
  {quietState c k b xs with flags := 0, group := jumpGroup r}

def jumpOut (r : Row) (c i : ℕ) : State := ⟨i,c,false,0,jumpGroup r,{}⟩

theorem jumpReset {r : Row} {t : ℕ} (ht : 0 < t) (lt : t ≤ 3) (s : State) :
    s.reset r t = s := by
  have ne : t ≠ r.start := by
    unfold Row.start Row.block
    split <;> omega
  simp [State.reset,ne]

theorem jumpBlock {r : Row} (hl : 4 ≤ r.last) : 4 ≤ r.block := by
  unfold Row.block
  omega

theorem jumpUpdate (r : Row) (t c k b i : ℕ) (xs : List ℕ) (hk : 0 < k) :
    updated t (jumpState r c k b xs)
      (quietMarks (jumpState r c k b xs) (quietSplit (jumpState r c k b xs) b i))
      (quietIdle k i) = ⟨quietActive i (quietBit t k b i),quietRest k b i xs⟩ :=
  quietUpdate t c k b i xs hk

theorem jumpTarget {r : Row} (hl : 4 ≤ r.last) {t : ℕ} (ht : t ≤ 3)
    (c k b i : ℕ) (xs : List ℕ) (hk : 0 < k) :
    target r t (jumpState r c k b xs)
      (quietMarks (jumpState r c k b xs) (quietSplit (jumpState r c k b xs) b i))
      (quietIdle k i) =
    if t = 3 then jumpOut r c i else
      jumpState r c i (quietBit t k b i) (quietRest k b i xs).mergeSort := by
  have off : ¬ t ≥ r.block := by have := jumpBlock hl; omega
  have close : closing r t = decide (t = 3) := by
    apply Bool.eq_iff_iff.mpr
    simp [closing,Nat.mod_eq_of_lt (by omega : t < 4),show t ≠ r.last by omega]
  rw [target]
  simp only [jumpUpdate r t c k b i xs hk,Marks.sort,activeSorted,close,decide_eq_true_eq,
    off,decide_false,Bool.false_and]
  by_cases h : t = 3 <;> simp [h,quietIdle,jumpOut,jumpState,quietState]

#print axioms jumpTarget
#print axioms jumpReset
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
