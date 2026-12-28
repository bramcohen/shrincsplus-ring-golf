import LateDirectSpanShape

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Rows
open Finset Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Census.LateLanes.Double _root_.Uniform2754.LateProduct.Fast.Bank.Run
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000

def Bound (p : Fin 44) (T : Span.Matrix) :=
  ∀ d ∈ degrees p, ∀ a r, a+r+d ≤ 28 → levels p d a r ≤ T d a r

variable {p : Fin 44} {T : Span.Matrix} {n : ℕ}

theorem panel_bound (h : Bound p T) (small : ∀ d a r, T d a r ≤ 2^224-1)
    (hn : n ≤ 28) (M : Finset ℕ) (keep : ℕ → Bool) (L : List Census.Tick)
    (sub : M ⊆ degrees p) (same : ∀ d, keep d = true ↔ d ∈ M)
    (hm : ∀ d ∈ M, d ≤ 28) (len : L.length ≤ n) (ok : ∀ t ∈ L, charge t ≤ 2^13) :
    readAt n (blockPanel n M (levels p)) L ≤
      walk n L (Span.seed n keep T) 0 &&& (2^Span.bits n-1) := by
  rw [readAtEq n _ _ _ hm len hn ok,panelEq _ _ _ hm (len.trans hn) ok,
    acceleratedEq _ _ _ hm,Census.LateLanes.Double.finish n keep M T L same small ok len]
  exact sum_le_sum fun d hd => tick_mono L d 0 0 (fun a r har => h d (sub hd) a r (by omega))

theorem pool_bound (h : Bound p T) (small : ∀ d a r, T d a r ≤ 2^224-1)
    (hn : n ≤ 28) (hm : ∀ d ∈ degrees p, d ≤ 28) (j s : ℕ) (hj : j ≤ n) (hs : s ≤ j) :
    readyPool n p n 0 false j s ≤ Span.pool T n p.val j s := by
  have eq : coarseCount n 0 j s = j-s := by unfold coarseCount; omega
  rw [readyPool,eq,emitPoolEq,pool_shape]
  refine panel_bound h small hn _ _ _ (Subset.refl _) (degree_ok p) hm ?_ ?_
  · simp only [Code,List.length_map,stripeLength (show s+(j-s) ≤ n by omega)]
    exact le_rfl
  intro t ht
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
  exact pooledBound p x

theorem fine_bound (h : Bound p T) (small : ∀ d a r, T d a r ≤ 2^224-1)
    (hn : n ≤ 28) (hm : ∀ d ∈ degrees p, d ≤ 28) (w : Window) (o : Bool) (j s : ℕ) :
    ready n p n w o j s ≤ Span.fine T n p.val (pack w) o j s := by
  simp only [ready,Span.fine,show (pack w).x = w.x from rfl]
  split
  · rename_i fit
    have eq (f : Fin 3 → ℕ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
      simp [Fin.sum_univ_succ]
    refine le_trans ?_ (le_of_eq (eq (fun i => Span.piece T n p.val (pack w) o j s i.val)))
    refine sum_le_sum fun i _ => ?_
    have sub := filter_subset (fun d => bucket p d = i) (degrees p)
    have hi : ∀ d ∈ (degrees p).filter (fun j => bucket p j = i), d ≤ 28 :=
      fun d hd => hm d (sub hd)
    have size := shapeBound p (peak p i) n w o j s
    rw [gatedEq _ _ _ _ _ _ _ _ _ hi fit le_rfl hn size,fine_shape]
    exact panel_bound h small hn _ _ _ sub (bag_ok p i) hi (shapeLen _ _ _ _ _ _ fit).le size
  exact le_rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Rows
