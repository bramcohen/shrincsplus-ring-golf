import ReaderMeasureSource2752

/-! Replace the normalized copies of free words and save the displaced words.
The domain may depend on the fine index. See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Alias29.U2752.Coupled (Cells fillFree)
open Short2755.Primary.RootGame.Alias29.External
open Uniform2752.Reuse.Mask (avgKeys nu)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000
set_option exponentiation.threshold 550

structure Copies (s : Space) where
  old : s.Fine → Query → Ans
  put : s.Fine → (Query → Ans) → s.Fine
  domain : ∀ i f, s.cells (put i f) = s.cells i
  price : ∀ i f, s.price (put i f) = s.price i
  read : ∀ i f q, q ∈ s.cells i → old (put i f) q = f q
  localize : ∀ i f g, (∀ q ∈ s.cells i, f q = g q) → put i f = put i g
  undo : ∀ i f, put (put i f) (old i) = i

namespace Copies
variable {s : Space} (c : Copies s) (n : ℕ)

def changed (i : s.Fine) (w : Words (s.cells i)) :=
  c.put i (fillFree (c.old i) w)

def exchange (b : s.Leaf n) : s.Leaf n :=
  ⟨c.changed b.1 b.2.1,(fun q => c.old b.1 q.val),b.2.2⟩

theorem back (i : s.Fine) (w : Words (s.cells i)) :
    c.changed (c.changed i w) (fun q => c.old i q.val) = i := by
  unfold changed
  refine Eq.trans (c.localize _ _ (c.old i) ?_) (c.undo _ _)
  intro q hq
  rw [fillFree,dif_pos hq]

theorem twice : Function.Involutive (c.exchange n) := by
  rintro ⟨i,w,d⟩
  have step (j : s.Fine) (h : j = i) :
      (⟨j,(fun q => c.old (c.changed i w) q.val),d⟩ : s.Leaf n) = ⟨i,w,d⟩ := by
    subst j
    have e : (fun q : Cells (s.cells i) => c.old (c.changed i w) q.val) = w := by
      funext q
      rw [changed,c.read _ _ _ q.property,fillFree,dif_pos q.property]
    rw [e]
  exact step _ (c.back i w)

def perm : Equiv.Perm (s.Leaf n) :=
  ⟨c.exchange n,c.exchange n,c.twice n,c.twice n⟩

theorem stable (b : s.Leaf n) : s.wt n (c.perm n b) = s.wt n b := by
  change s.wt n (c.exchange n b) = _
  simp only [Space.wt,exchange,changed,c.price,Space.Pair,c.domain]

#print axioms back
#print axioms twice
#print axioms stable
end Copies

variable (D : Finset Query) (coin : Draw) (tree : RawTable × Unit → coin.I → Block (D → Ans))
    (e : Extension (start D coin tree)) (n : ℕ) (c : Copies e.space)

theorem exchanged_rep :
    (source D coin tree e n (c.perm n)).Represents (avgKeys nu (Experiment.original D)) :=
  source_rep D coin tree e n (c.perm n) (c.stable n)

#print axioms exchanged_rep
end
end Uniform2752.Reader.Prep.Measure
