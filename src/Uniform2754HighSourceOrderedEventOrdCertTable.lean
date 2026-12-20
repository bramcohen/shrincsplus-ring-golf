import Uniform2754HighSourceOrderedEventOrdSliceAssembly
/-!
Certificate tables by site type (danieljperry-c1).  Additive, new names.  No `sorry`.  No blanket Mathlib import.
Imports OrdSliceAssembly (`cutB`, `cutB_le_cert`).

The per-type certificate: a `CertTable T` gives the activity, `f` and `th` of each site type `t : T`.  `ok3 u t1 t2 t3` are
the site conditions at a site of type `t1` whose successors have types `t2`, `t3` (`f, th >= 1`, the `O` and `E` clauses);
`okEnd te te'` the end clauses at the cut site (`f te <= act te * th te'`, the cut clause of `Z3b_cut_le`).  Both are
decidable; a finite table of allowed triples is checked by `norm_num [CertTable.ok3]` or `decide +kernel` (sample at the
end: the s10 kid fixed point).  `cutB_le_table` turns a type assignment `ty : N -> T` along the line from the cut, with
all consecutive triples allowed, into `cutB <= (1 + a_cut * th (ty 0)) * prod of f over the line`; `Pf_eq_prod` writes
the product as a `Finset` product for the counting by type.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### Certificate tables by site type -/

/-- `Pf` as a product over the sites. -/
theorem Pf_eq_prod (f : ℕ → ℚ) : ∀ m i, Pf f m i = ∏ j ∈ Finset.range m, f (i + j) := by
  intro m
  induction m with
  | zero => intro i; simp [Pf]
  | succ m ih =>
    intro i
    rw [Pf, ih (i + 1), Finset.prod_range_succ', Nat.add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    omega

/-- A certificate table over a type `T` of site types: the activity, `f` and `th` of each type. -/
structure CertTable (T : Type) where
  act : T → ℚ
  f : T → ℚ
  th : T → ℚ

namespace CertTable

variable {T : Type}

/-- The site conditions at a site of type `t1` whose two successors have types `t2`, `t3`: `f, th >= 1`, the `O`
condition and the `E` condition.  A finite table of allowed triples is checked by `decide` or `norm_num`. -/
def ok3 (tb : CertTable T) (u : ℚ) (t1 t2 t3 : T) : Prop :=
  1 ≤ tb.f t1 ∧ 1 ≤ tb.th t1 ∧ 1 + tb.act t1 * tb.th t2 ≤ tb.th t1 * tb.f t1 ∧
    tb.f t2 + u * tb.act t1 * tb.act t2 * tb.th t3 ≤ tb.f t1 * tb.f t2

instance (tb : CertTable T) (u : ℚ) (t1 t2 t3 : T) : Decidable (tb.ok3 u t1 t2 t3) := by
  unfold ok3; infer_instance

/-- The conditions at the end of the line: the cut site has type `te` (its activity is the activity of the cut) and the
site after it type `te'`; `f te <= act te * th te'` is the cut clause of `Z3b_cut_le`. -/
def okEnd (tb : CertTable T) (te te' : T) : Prop :=
  1 ≤ tb.f te ∧ 1 ≤ tb.th te ∧ 1 ≤ tb.th te' ∧ tb.f te ≤ tb.act te * tb.th te'

instance (tb : CertTable T) (te te' : T) : Decidable (tb.okEnd te te') := by
  unfold okEnd; infer_instance

end CertTable

/-- THE TABLE FORM OF THE CUT BOUND.  Types `ty j` along the line from the cut `c` (`j = 0 .. 2047`), the cut site itself at
`j = 2048`, a virtual type at `j = 2049`; the activities agree with the table, every consecutive triple of the line is
allowed, and the end clauses hold.  Then `cutB <= (1 + a_cut * th (ty 0)) * prod of f over the line`. -/
theorem cutB_le_table {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v)
    (c : ZMod 2049) {T : Type} (tb : CertTable T) (ty : ℕ → T)
    (hty : ∀ j : ℕ, j ≤ 2048 → act (c + (j : ZMod 2049)) = tb.act (ty j))
    (h3 : ∀ j : ℕ, j < 2048 → tb.ok3 u (ty j) (ty (j + 1)) (ty (j + 2)))
    (hend : tb.okEnd (ty 2048) (ty 2049)) :
    cutB u act c ≤ (1 + act (c - 1) * tb.th (ty 0)) * Pf (fun j => tb.f (ty j)) 2048 0 := by
  have hc : act (c + ((2048 : ℕ) : ZMod 2049)) = act (c - 1) := by rw [last_eq]
  have hcut : act (c - 1) = tb.act (ty 2048) := by rw [← hc]; exact hty 2048 le_rfl
  refine cutB_le_cert (f := fun j => tb.f (ty j)) (th := fun j => tb.th (ty j)) hu hu1 hact c ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rcases Nat.lt_or_ge j 2048 with h | h
    · exact (h3 j h).1
    · have : j = 2048 := by omega
      subst this; exact hend.1
  · intro j hj
    rcases Nat.lt_or_ge j 2048 with h | h
    · exact (h3 j h).2.1
    · rcases Nat.lt_or_ge j 2049 with h' | h'
      · have : j = 2048 := by omega
        subst this; exact hend.2.1
      · have : j = 2049 := by omega
        subst this; exact hend.2.2.1
  · rw [hcut]; exact hend.2.2.2
  · intro j hj
    have := (h3 j hj).2.2.1
    rw [hty j (by omega)]
    exact this
  · intro j hj
    have := (h3 j hj).2.2.2
    rw [hty j (by omega), hty (j + 1) (by omega)]
    exact this

#print axioms Pf_eq_prod
#print axioms cutB_le_table

/-! ### A sample check at the s10 kid fixed point (illustration of the finite check) -/

/-- Three site types: background, kid of a kid block at its fixed point, the cut site read as a kid. -/
inductive Ty3 | BG | K | C
  deriving DecidableEq

/-- Amine's s10 values rounded up at the ninth digit: `a_K = 5.280878458`, `f_K = 5.382866811`, `th_K = 9.805041284`,
`a_BG = 1.5659e-5`, `f_BG = 1.000000001`, `th_BG = 1.00001566`. -/
def tbl10 : CertTable Ty3 where
  act | .BG => 15659 / 1000000000 | .K => 5280878458 / 1000000000 | .C => 5280878458 / 1000000000
  f | .BG => 1000000001 / 1000000000 | .K => 5382866811 / 1000000000 | .C => 1
  th | .BG => 100001566 / 100000000 | .K => 9805041284 / 1000000000 | .C => 1

example : tbl10.ok3 (8628 / 100000) .K .K .K := by
  unfold CertTable.ok3 tbl10; norm_num

example : tbl10.ok3 (8628 / 100000) .K .K .K := by decide +kernel

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
