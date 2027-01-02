import HeavyEarlyPool2752
import HeavyStreamAdvance2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open LoadFamily
variable {r : Row} {t : ℕ}

def item (r : Row) (t : ℕ) (x : State × ℕ) : BatchItem :=
  let s := x.1.reset r t
  (masked s {},matrix r t s.center s.marks x.2)

def batches (r : Row) (t : ℕ) (l : Layer) := pooled (l.map (item r t))

theorem batch_ok {l : Layer} (ok : AllCounts r l) (t : ℕ) : valid r (batches r t l) := by
  apply pooled_ok
  intro b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  have h := (ok x hx).reset t
  exact ⟨h.busy,h.count,Nat.zero_le _⟩

theorem batch_eq {l : Layer} (ok : AllCounts r l)
    (op : closing r t = false) (cl : closing r (t+1) = true) (lt : t < r.last)
    (f : State → ℚ) :
    value (step rankPrice r t (step rankPrice r (t+1) f)) l =
      total r t f (batches r t l) := by
  rw [batches,pooled_eq,total,List.map_map,value]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  let s := x.1.reset r t
  have h := (ok x hx).reset t
  have a : Counts r (masked s {}) := ⟨h.busy,h.count,Nat.zero_le _⟩
  exact matrix_eq op cl a lt x.1 s.marks rfl h.active x.2 f

def deliver (r : Row) (t : ℕ) (b : BatchItem) : Parcels :=
  (List.range (b.1.center+1)).flatMap fun i =>
    (uniformMoves r t b.1 i).map fun v =>
      (dest r t b.1 v,up v (b.2 i v.check v.center))

theorem deliver_ok {b : BatchItem} (ok : Counts r b.1) (lt : t < r.last) :
    ClosePool.valid r (deliver r t b) := by
  intro y hy
  obtain ⟨i,hi,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  exact dest_ok (uniform_fit ok lt (Nat.le_of_lt_succ (List.mem_range.mp hi)) hv) t

theorem deliver_bound (r : Row) (t : ℕ) (b : BatchItem) (f : State → ℚ)
    (nn : ∀ x, 0 ≤ f x) :
    eval r t b.1 f b.2 ≤ ClosePool.total r (t+1) f (deliver r t b) := by
  rw [eval,ClosePool.total,deliver,sum_bind]
  apply List.sum_le_sum
  intro i _
  rw [List.map_map]
  apply List.sum_le_sum
  intro v _
  exact linear_up r (t+1) (dest r t b.1 v) v (b.2 i v.check v.center) f nn

#print axioms batch_ok
#print axioms batch_eq
#print axioms deliver_ok
#print axioms deliver_bound
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
