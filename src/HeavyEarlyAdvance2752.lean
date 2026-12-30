import HeavyEarlyEmit2752
import HeavyStreamRun2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

variable {r : Row} {t : ℕ} {l : Layer}

def parcels (r : Row) (t : ℕ) (l : Layer) :=
  Stream.build ((batches r t l).flatMap (deliver r t))

def advance (r : Row) (t : ℕ) (l : Layer) := Stream.finish r (t+1) (parcels r t l)

theorem advance_ok (ok : AllCounts r l) (lt : t < r.last) :
    AllCounts r (advance r t l) := by
  have h : ClosePool.valid r (parcels r t l) := by
    apply Stream.build_ok
    intro y hy
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    exact deliver_ok (batch_ok ok t b hb) lt y hy
  apply collect_ok
  intro x hx
  obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
  exact output_ok (h v hv) _ v.2 x hx

theorem advance_bound (ok : AllCounts r l) (lt : t < r.last) (ph : t%4 = 2)
    (f : State → ℚ) (nn : ∀ x, 0 ≤ f x) :
    value (step rankPrice r t (step rankPrice r (t+1) f)) l ≤ value f (advance r t l) := by
  have op : closing r t = false := by simp [closing,ph,lt.ne]
  have cl : closing r (t+1) = true := by simp [closing,show (t+1)%4 = 3 by omega]
  rw [batch_eq ok op cl lt,advance,Stream.finish,value_collect]
  refine le_trans (b := ClosePool.total r (t+1) f (parcels r t l)) ?_ ?_
  · rw [parcels,Stream.build_eq,total,ClosePool.total,sum_bind]
    exact List.sum_le_sum fun b _ => deliver_bound r t b f nn
  rw [ClosePool.total,value,sum_bind]
  exact List.sum_le_sum fun v _ => output_bound cl v.1 v.2 f nn

#print axioms advance_ok
#print axioms advance_bound
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
