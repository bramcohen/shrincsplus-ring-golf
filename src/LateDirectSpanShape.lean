import LateDirectSpanRead
import Uniform2754ChainOrderedProofNativeReady

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Rows
open Finset Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Census.LateLanes.Double _root_.Uniform2754.LateProduct.Fast.Bank.Run
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2900000

theorem degree_ok (p : Fin 44) (d : ℕ) :
    Span.degree p.val d = true ↔ d ∈ degrees p := by
  have small : ∀ t : Fin 44, 40 ≤ t.val → Census.maxDegree t = 2^(44-t.val)+1 := by
    decide +kernel
  by_cases h : p.val < 40
  · simp [Span.degree,degrees,h]
  simp [Span.degree,degrees,h,small p (by omega)]

theorem bag_ok (p : Fin 44) (i : Fin 3) (d : ℕ) :
    (Span.degree p.val d && decide (Span.bucket p.val d = i.val)) = true ↔
      d ∈ (degrees p).filter (fun j => bucket p j = i) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,degree_ok,mem_filter]
  have h : Span.bucket p.val d = (bucket p d).val := by
    change (if d ≤ 2+lag p then 0 else if d ≤ 6+lag p then 1 else 2) = _
    unfold bucket
    split_ifs <;> rfl
  rw [h,Fin.val_inj]

theorem peak_eq (p : Fin 44) (i : Fin 3) : Span.peak p.val i.val = peak p i := by
  fin_cases i <;> rfl

def pack (w : Window) : State := ⟨w.k,w.x,w.y,w.z,w.tx,w.ty,w.tz⟩

theorem pool_shape (p : Fin 44) (n j s : ℕ) (T : Span.Matrix) :
    Span.pool T n p.val j s =
      walk n (Code (pooled p) n s (j-s)) (Span.seed n (Span.degree p.val) T) 0 &&&
        (2^Span.bits n-1) := by
  simp only [Span.pool,Code,stripe,List.map_append,List.map_replicate,join,repeat_tick]
  rfl

theorem fine_shape (p : Fin 44) (n : ℕ) (w : Window) (o : Bool) (j s : ℕ)
    (i : Fin 3) (T : Span.Matrix) :
    Span.piece T n p.val (pack w) o j s i.val =
      walk n (shape (detailed p (peak p i)) n w o j s)
        (Span.seed n (fun d => Span.degree p.val d && decide (Span.bucket p.val d = i.val)) T)
        0 &&& (2^Span.bits n-1) := by
  simp only [Span.piece,peak_eq,Span.part,shape,strip,join,repeat_tick]
  rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Rows
