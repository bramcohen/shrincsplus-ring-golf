import Uniform2752RetainedPrefixCredit

/-! Apply the fresh and released numerator bounds to all possible
next names. Charge the excess either to a matching edge or to a
fixed allowance for its source. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {I X : Type} [Fintype X] {q u : ℕ}
    (o : Fin u) (B : Finset (Fin q)) (p : X → Interval)
    (pick : X → I → Fin q) (extra : X → X → ℚ)
    (x : X) (s : Ledger I (Fin q) X) (credit : X → ℚ)

def increment (src dst : Interval) : ℚ :=
  Local.delta (src.dst * 2^(dst.start-src.finish)) (dst.start-src.finish) dst.src

theorem position_sum [DecidableEq X] (hq : 0 < q) (hz : (p x).src < 2049) (no : (p x).continued = false)
    (D : ℕ) (exclude : (s.2.image (pick x)).card + D ≤ q)
    (nn : ∀ y, 0 ≤ credit y)
    (cover : ∀ l ∈ s.2.image (pick x), ∀ y, s.1.val l = some y →
      increment (p y) (p x) ≤ credit y + extra x y * scale (p x))
    (outside : ∀ l ∈ s.2.image (pick x), s.1.val l = none → l ∉ B) :
    ∑ l, residual o B p pick extra x s l ≤
      (Local.basicPrice u q (p x).start - D + ∑ y, credit y) / scale (p x) := by
  let P := s.2.image (pick x)
  let w := residual o B p pick extra x s
  let c := fun l => (s.1.val l).elim 0 credit
  let A := Local.basicPrice u q (p x).start
  let m := scale (p x)
  have hm : 0 < m := scale_pos _
  have hq' : (0:ℚ) < q := by positivity
  have hA : (q : ℚ) ≤ A := le_max_left _ _
  have cap (l : Fin q) (hl : l ∈ P) : w l * m - c l ≤ A / q := by
    have cpos : 0 ≤ c l := by
      unfold c
      cases s.1.val l with
      | none => exact le_rfl
      | some y => exact nn y
    rw [sub_le_iff_le_add,← le_div_iff₀ hm]
    unfold w residual
    rw [if_pos hl]
    refine max_le (div_nonneg (add_nonneg (div_nonneg (hq'.le.trans hA) hq'.le) cpos) hm.le) ?_
    rw [sub_le_iff_le_add]
    have eq : (p x).rate u o.val (prior o B p s l) =
        numerator u o.val (p x).start (p x).src (prior o B p s l) / m := by
      simp only [Interval.rate,no,Bool.false_eq_true,if_false,m,scale,div_mul_eq_div_div]
    rw [eq,div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
    unfold c prior release
    cases h : s.1.val l with
    | none =>
      simp only [Option.elim,initial,if_neg (outside l hl h),numerator,zero_mul,add_zero]
      exact Local.fresh_le o.isLt hz hq _
    | some y =>
      simp only [Option.elim,numerator]
      have bound := cover l hl y h
      rw [add_assoc]
      exact (sub_le_iff_le_add.mp (Local.release_basic _ _ _ _ _ _ hq)).trans
        (add_le_add le_rfl bound)
  have main : ∑ l ∈ P, (w l * m - c l) ≤ A - D := by
    apply basic_sum P _ D A
    · simpa using hq'
    · simpa using hA
    · simpa using exclude
    simpa using cap
  rw [sum_sub_distrib,← sum_mul] at main
  rw [le_div_iff₀ hm,← sum_subset (subset_univ P) (f := w)
    (fun l _ hl => if_neg hl)]
  exact (sub_le_iff_le_add.mp main).trans (add_le_add le_rfl (collect s P credit nn))

#print axioms position_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
