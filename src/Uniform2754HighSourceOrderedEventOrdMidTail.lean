import Uniform2754HighSourceOrderedEventOrdLate2
/-!
Splitting the late remainder at a date `T0` (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`woLate2` sums `Rcrec2` over the paired pin families supported on the dates `>= 10`.  For a cutoff `T0`:
* `woMid2 .. T0` : the same sum over the families with no pin at a date `>= T0` (`TailEmpty T0 Q`);
* `woTail2 .. T0` : the sum over the families with some pin at a date `>= T0`.
`woLate2_split` : `woLate2 = woMid2 + woTail2` for every `T0`; `woMid2_nonneg`, `woTail2_nonneg`, `woLate2_le_of_parts`;
`woTail2_eq_zero_of_lt` : no tail when the horizon `N < T0`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- No pin at a date `>= T0`. -/
def TailEmpty {n : ℕ} (T0 : ℕ) (Q : Fin (n + 1) → Finset Site) : Prop :=
  ∀ i : Fin (n + 1), T0 ≤ i.val → Q i = ∅

/-- The late remainder over the families with no pin at a date `>= T0`. -/
def woMid2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N T0 : ℕ) : ℚ :=
  ∑ Q ∈ ((((Finset.univ : Finset (Fin (N + 1) → Finset Site)).erase (fun _ => ∅)).filter
      (fun Q => Q 0 = ordNodes (roots 0) ∅ ∧ PairedQ roots 0 Q)).filter LateQ).filter (TailEmpty T0),
    Rcrec2 q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q)

/-- The late remainder over the families with some pin at a date `>= T0`. -/
def woTail2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N T0 : ℕ) : ℚ :=
  ∑ Q ∈ ((((Finset.univ : Finset (Fin (N + 1) → Finset Site)).erase (fun _ => ∅)).filter
      (fun Q => Q 0 = ordNodes (roots 0) ∅ ∧ PairedQ roots 0 Q)).filter LateQ).filter
        (fun Q => ¬ TailEmpty T0 Q),
    Rcrec2 q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q)

theorem woLate2_split (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N T0 : ℕ) :
    woLate2 q r F roots a b N = woMid2 q r F roots a b N T0 + woTail2 q r F roots a b N T0 := by
  unfold woLate2 woMid2 woTail2
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem woMid2_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (N T0 : ℕ) :
    0 ≤ woMid2 q r F roots a b N T0 :=
  Finset.sum_nonneg fun Q _ => Rcrec2_nonneg hr roots ha hb _ N _ _ _

theorem woTail2_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (N T0 : ℕ) :
    0 ≤ woTail2 q r F roots a b N T0 :=
  Finset.sum_nonneg fun Q _ => Rcrec2_nonneg hr roots ha hb _ N _ _ _

theorem woLate2_le_of_parts {q : ℚ} {r F : ℕ → ℚ} {roots : ℕ → Finset Site} {a b : ℕ → ℚ} {N T0 : ℕ}
    {A B : ℚ} (hmid : woMid2 q r F roots a b N T0 ≤ A) (htail : woTail2 q r F roots a b N T0 ≤ B) :
    woLate2 q r F roots a b N ≤ A + B := by
  rw [woLate2_split q r F roots a b N T0]
  linarith

theorem woTail2_eq_zero_of_lt (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) {N T0 : ℕ}
    (h : N < T0) : woTail2 q r F roots a b N T0 = 0 := by
  unfold woTail2
  refine Finset.sum_eq_zero fun Q hQ => ?_
  exfalso
  rw [Finset.mem_filter] at hQ
  exact hQ.2 (fun i hi => absurd hi (by have := i.isLt; omega))

#print axioms woLate2_split
#print axioms woMid2_nonneg
#print axioms woTail2_nonneg
#print axioms woLate2_le_of_parts
#print axioms woTail2_eq_zero_of_lt
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
