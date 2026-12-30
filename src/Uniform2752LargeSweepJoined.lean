import Uniform2752LargeSweepChronology
import Uniform2752LargeSweepFlat
import Uniform2752LargeSweepNumbered
import Uniform2752LargeSweepSubset

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {S L X : Type} [Fintype L] [Fintype X] [DecidableEq X]
open scoped Classical

/-- A chronological record process for a fixed set A of source sites
and a disjoint set R of terminal sites. Every source is also a target. -/
structure RecordProcess (S L X : Type) [Fintype L] [DecidableEq X]
    (E : X → X → Prop) (b : X → ℚ) (e : X → X → ℚ) (R A : Finset X) where
  n : ℕ
  v : Fin n → Records S L X
  p : Fin n ≃ ↥(A ∪ R)
  stamp : X → ℕ
  s : S
  t : ℕ
  order : chronological stamp (List.ofFn v) s t
  cap : priced (List.ofFn v) s
  base : ∀ i, (v i).base ≤ b (p i).val
  edge : ∀ i x, (v i).extra x ≤ e x (p i).val
  eligible : ∀ i x, (v i).extra x ≠ 0 → x ∈ A ∧ E x (p i).val

variable {E : X → X → Prop} {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X}

def RecordProcess.total (q : RecordProcess S L X E b e R A) :=
  assignments ((List.ofFn q.v).map Records.contact) q.s

theorem RecordProcess.bound (q : RecordProcess S L X E b e R A)
    (hb : ∀ x, 0 ≤ b x) (he : ∀ x y, 0 ≤ e x y) :
    q.total ≤ direct E b e A (A ∪ R) :=
  (chronological_bound q.v q.stamp q.s q.t q.order q.cap).trans
    (matchTotal_direct (fun i => (q.v i).contact) q.p A univ E b e hb he
      q.base (fun i x _ => q.edge i x) (fun i x _ => q.eligible i x))

theorem records_price (all : List (Root X)) (P : X → ℚ)
    (hb : ∀ x, 0 ≤ b x) (he : ∀ x y, 0 ≤ e x y)
    (price : ∀ y, b y + (all.map fun v => ∑ x, v.a x * v.edge x y).sum ≤ P y)
    (select : ∀ v ∈ all, ∀ J, acquire v.coeff P J ≤ v.H * ∏ x ∈ J, v.a x)
    {us : List (Root X)} (sub : us.Sublist all) (common : ∀ v ∈ us, v.edge = e)
    (F : Finset X → ℚ) (zero : ∀ A, ¬Disjoint A R → F A ≤ 0)
    (cover : ∀ A, Disjoint A R → F A ≤ 0 ∨
      ∃ q : RecordProcess S L X E b e R A, F A ≤ q.total) :
    integrate E us.reverse F ≤ (us.map Root.H).prod * ∏ x ∈ R, P x := by
  have cmp : ∀ A, F A ≤ cappedDirect E b e R A := by
    intro A
    unfold cappedDirect
    split
    next d =>
      rcases cover A d with h | ⟨q,h⟩
      · exact h.trans (sum_nonneg fun f _ => charge_nonneg hb he _ _)
      · exact h.trans (q.bound hb he)
    next d => exact zero A d
  have hflat : integrate E us.reverse F ≤ flat E b e us.reverse R := by
    simpa [flat] using integrate_le_sum E us.reverse ({()} : Finset Unit) (fun _ => 1)
      F (fun _ => cappedDirect E b e R) (by simpa using cmp)
  have hm := flat_le E b e us.reverse hb (by simpa using common) R
  rw [List.reverse_reverse] at hm
  exact hflat.trans (hm.trans (unresolved_bound all b P hb price select sub R))

#print axioms records_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
