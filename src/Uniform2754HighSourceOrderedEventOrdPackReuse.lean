import Uniform2754HighSourceOrderedEventOrdPackWitness

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw
open _root_.Alias29.FastRows

structure Same (a b : ℕ) : Prop where
  table : _root_.Alias29.FastRows.lookup a = _root_.Alias29.FastRows.lookup b
  cap : _root_.Alias29.FastRows.cap a = _root_.Alias29.FastRows.cap b
  size : _root_.Alias29.FastRows.radix a = _root_.Alias29.FastRows.radix b

variable {a b : ℕ} (h : Same a b)
include h

theorem Same.weights : weight a = weight b := by
  funext i t
  have hc : cut a i t = cut b i t := by
    funext d
    rw [cut,cut,h.table,h.cap]
  have he : _root_.Alias29.FastRows.packed a = _root_.Alias29.FastRows.packed b := by
    unfold _root_.Alias29.FastRows.packed
    rw [h.table,h.size]
  unfold weight
  rw [hc]
  dsimp only
  unfold cnt chunk
  rw [he]

theorem Same.walks : walk a = walk b := by
  funext i mask stay join z n
  induction n with
  | zero =>
    funext T c
    rw [walk,walk,h.weights]
  | succ n ih =>
    funext T c
    rw [walk,walk,ih]

theorem Same.valid (w : Witness) (ha : w.Valid a) : w.Valid b := by
  refine ⟨ha.nonempty,?_,?_⟩
  · have he : matchesAt a w.h w.p w.s w.labels w.L w.book =
        matchesAt b w.h w.p w.s w.labels w.L w.book := by
      funext i
      simp only [matchesAt,value,h.walks]
    have hf := ha.checked
    unfold defects at hf ⊢
    rw [he,h.size] at hf
    exact hf
  simpa only [h.size] using ha.copies

theorem Same.row (w : Witness) (m n bits scale R word : ℕ)
    (ha : w.Row a m n bits scale R word) : w.Row b m n bits scale R word := by
  constructor
  · simpa only [compress,down,denominator,h.size] using ha.capacity
  simpa only [compress,down,denominator,h.size] using ha.checked

#print axioms Same.valid
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
