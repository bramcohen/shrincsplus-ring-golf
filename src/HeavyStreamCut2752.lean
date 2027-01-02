import HeavyStreamAdvance2752
import HeavyReplayLoss2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

def keep (cut t : ℕ) (l : Layer) := if t%4 = 3 then l else keepLayer cut l
def omitLayer (cut t : ℕ) (l : Layer) := if t%4 = 3 then [] else dropLayer cut l

theorem split_value (f : State → ℚ) (cut t : ℕ) (l : Layer) :
    value f l = value f (keep cut t l) + value f (omitLayer cut t l) := by
  by_cases e : t%4 = 3
  · simp [e,keep,omitLayer,value]
  simpa only [e,keep,omitLayer,if_false] using value_split f cut l

theorem keep_ok {r : Row} {l : Layer} (cut t : ℕ) (h : AllCounts r l) :
    AllCounts r (keep cut t l) := by
  unfold keep
  split
  · exact h
  exact fun v hv => h v (List.mem_filter.mp hv).1

theorem omit_ok {r : Row} {l : Layer} (cut t : ℕ) (h : AllCounts r l) :
    AllCounts r (omitLayer cut t l) := by
  unfold omitLayer
  split
  · intro v hv
    simp at hv
  exact fun v hv => h v (List.mem_filter.mp hv).1

def grow (r : Row) (t : ℕ) (x : ℚ) : ℚ :=
  if x = 0 then 0 else (⌈growth r t * x⌉ : ℤ) + (roundingAllowance r.lanes : ℚ)

theorem grow_le (r : Row) (t : ℕ) (x : ℚ) : growth r t * x ≤ grow r t x := by
  unfold grow
  split
  · next e => rw [e,mul_zero]
  exact (Int.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

#print axioms split_value
#print axioms keep_ok
#print axioms omit_ok
#print axioms grow_le
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
