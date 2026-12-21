import Uniform2754IncompleteD1QuietMarks

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem quietBlock {r : Row} (last : r.last ≤ 3) : r.block = 0 :=
  by rw [Row.block,Nat.div_eq_of_lt (by omega : r.last < 4),zero_mul]

theorem quietReset {r : Row} (last : r.last ≤ 3) {t : ℕ} (ht : 0 < t) (s : State) :
    s.reset r t = s := by simp [State.reset,Row.start,quietBlock last,ht.ne']

theorem quietFlag {r : Row} (last : r.last ≤ 3) {t : ℕ} (ht : t ≤ 3) :
    flag r t = 8 := by
  rw [flag,quietBlock last,show (t+12-0)/4 = 3 by omega]

theorem quietOpen {r : Row} (last : r.last ≤ 3) {t : ℕ} (ht : t < r.last) :
    closing r t = false := by simp [closing,ht.ne,show t%4 ≠ 3 by omega]

theorem activeSorted (i b : ℕ) : (quietActive i b).mergeSort = quietActive i b := by
  rw [quietActive]
  split
  · simp
  exact List.perm_replicate.mp (List.mergeSort_perm _ _)

def quietNext (t c k b i : ℕ) (xs : List ℕ) :=
  quietState c i (quietBit t k b i) (quietRest k b i xs).mergeSort

theorem quietTarget {r : Row} (last : r.last ≤ 3) {t : ℕ} (ht : t < r.last)
    (c k b i : ℕ) (xs : List ℕ) (hk : 0 < k) :
    target r t (quietState c k b xs)
      (quietMarks (quietState c k b xs) (quietSplit (quietState c k b xs) b i))
      (quietIdle k i) = quietNext t c k b i xs := by
  rw [target]
  simp only [quietOpen last ht,quietFlag last (ht.le.trans last),Bool.false_eq_true,if_false,
    quietUpdate t c k b i xs hk,Marks.sort,activeSorted]
  unfold quietNext
  split <;> simp [quietState,quietIdle]

#print axioms quietTarget
#print axioms quietReset
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
