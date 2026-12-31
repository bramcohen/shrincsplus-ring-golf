# Certifying a projection onto the common Window

This makes the [state criterion](WindowProduct2752.md) independent of
the number of concrete histories, the numbering of actions, and the
particular terminal payment. Work in
`Uniform2754.BlockFold.WindowProduct` at e63be74a5. Use a finite history
type H, state type S, concrete choices A, stored choices C and labels B.
Here π records exactly the persistent information at the boundary.

## Statements

```lean
open Uniform2754.BlockFold
variable {H S A C B : Type} [Fintype H] [Fintype S] [DecidableEq S]
  [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]

def Matches (π : H → S) (M : H → A → H → ℚ) (N : S → C → S → ℚ) : Prop :=
  ∀ h, (∀ a, ∃ c, pushWt Finset.univ π (M h a) = N (π h) c) ∧
       (∀ c, ∃ a, pushWt Finset.univ π (M h a) = N (π h) c)

theorem project_row (π : H → S) (w : H → ℚ) (V : Vec S ℚ) :
    (∑ x, w x * V (π x)) = ∑ s, pushWt Finset.univ π w s * V s

theorem project_best (π : H → S) {M : H → A → H → ℚ} {N : S → C → S → ℚ}
    (h : Matches π M N) (V : Vec S ℚ) :
    best M (V ∘ π) = best N V ∘ π

theorem project_fold (π : H → S) (M : B → H → A → H → ℚ)
    (N : B → S → C → S → ℚ) (h : ∀ b, Matches π (M b) (N b))
    (bs : List B) (V : Vec S ℚ) :
    foldVal (fun b => best (M b)) bs (V ∘ π) =
      foldVal (fun b => best (N b)) bs V ∘ π
```

## Argument

For project_row partition the full sum according to π x, using all S
as target. Missing fibers contribute zero. On the fiber of s the
continuation is V s, so distribute that constant over the sum of
weights. This proves equality including states outside the image.

For project_best fix h and select a maximizing concrete action.
The forward half of Matches gives one stored row with the same pushed
weights. By project_row its value agrees exactly and is at most the
stored maximum. For the other inequality start with a maximizing stored
action and use the reverse half. This works for rational coefficients
of either sign because only equality and order of individual row values
are used. In particular no inverse of π or common action numbering
is required. Proving one inclusion alone does not give equality.

For project_fold use induction on the label list generalizing the
continuation V. The empty case is definitional. Replace the concrete
head application by project_best, then apply the tail hypothesis to the
new stored continuation. This preserves the exact fold under every
projected seed. For a concrete entry distribution on H substitute this
equality into EntryMix. The result is EntryMixVia on the stored fold
by definition. For a rounded majorant, fold_bound_via additionally
requires nonnegative entry weights, kernel monotonicity and Reach.

An application must still establish that its actual seed factors
through π and that each legal row has its required match. Limit H to a
closed reachable subset if unreachable counterexamples would otherwise
interfere. This argument does not assert any such result for a tariff.
