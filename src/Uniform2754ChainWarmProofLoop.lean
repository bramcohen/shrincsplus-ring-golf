import Uniform2754ChainWarmProofBatch
import Uniform2754ChainBinsPolynomial
import Uniform2754ChainRimWarmShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

/-- The computation below is plain Nat arithmetic. Catalogue and weight inputs may
    use any encoding, subject to the independently checked lookup equalities. -/
def loop (w v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => loop w v i + w i * v i

theorem loopSum (w v : ℕ → ℕ) (n : ℕ) :
    loop w v n = ∑ i ∈ range n, w i * v i := by
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [loop,ih,sum_range_succ]

theorem loopBatch {ι : Type} {R n m : ℕ} {I : Finset ι} {w : ι → ℕ} {v : ι → ℕ → ℕ}
    {x : ℕ → ι} (h : Set.BijOn x (↑(range m)) (↑I))
    {W V : ℕ → ℕ} (hw : ∀ i < m,W i = w (x i)) (hv : ∀ i < m,V i = vec R n (v (x i))) :
    loop W V m = batch R n I w v := by
  rw [loopSum]
  unfold batch
  apply sum_bij (fun i _ => x i)
  · exact fun _ hi => h.mapsTo hi
  · exact fun _ hi _ hj e => h.injOn hi hj e
  · intro y hy
    obtain ⟨a,ha,ea⟩ := h.surjOn hy
    exact ⟨a,ha,ea⟩
  intro i hi
  rw [hw i (mem_range.mp hi),hv i (mem_range.mp hi)]

theorem rankLoop {R m M N : ℕ} (P : Shelf) (unit u p k q : ℕ) (K : PolicyRow) (I : Finset Key)
    (w : Key → ℕ) (d : ℕ) (b : Key) (same : ∀ x ∈ I,bucket x = b)
    {x : ℕ → Key} (h : Set.BijOn x (↑(range m)) (↑I))
    {W : ℕ → ℕ} {V : Bool → ℕ → ℕ}
    (hw : ∀ i < m,W i = w (x i))
    (hv : ∀ z i,i < m → V z i = vec R (b.live+1) (keyPrice P unit u p z (x i)))
    (boundW : ∀ i < m,W i ≤ M)
    (boundV : ∀ z i,i < m → vec 1 (b.live+1) (keyPrice P unit u p z (x i)) ≤ N)
    (fit : m*(M*N)<R) (f : Row → ℚ) :
    rank k q (lanes P unit u) K p (keyMass I w d) f =
    readBatch R (b.live+1) (loop W (V false) m) (d*unit)
      (fun j => f (chooseRow K p (b.next j 0))) +
    readBatch R (b.live+1) (loop W (V true) m) (d*unit)
      (fun j => f (chooseRow K p (b.next j 1))) := by
  rw [loopBatch h hw (hv false),loopBatch h hw (hv true)]
  refine rankBatch P unit u p k q K I w d b same ?_ f
  intro z
  let S := fun i => vec 1 (b.live+1) (keyPrice P unit u p z (x i))
  rw [←loopBatch h hw (show ∀ i < m,S i = vec 1 (b.live+1) (keyPrice P unit u p z (x i))
    from fun _ _ => rfl),loopSum]
  refine lt_of_le_of_lt ?_ fit
  simpa only [sum_const,card_range,smul_eq_mul] using
    (sum_le_sum (s:=range m) (f:=fun i => W i * S i) (g:=fun _ => M*N)
      (fun i hi => Nat.mul_le_mul (boundW i (mem_range.mp hi)) (boundV z i (mem_range.mp hi))))

#print axioms rankLoop
