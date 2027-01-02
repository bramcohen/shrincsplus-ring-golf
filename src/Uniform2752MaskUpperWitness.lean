import Uniform2752MaskRows
/-!
# The upper zero witness W* of UpperLaw §4 and its constancy on F(i)

docs/reduction/Uniform2754WorkerThreeUpperLaw.md §4.1: for top, suffix and branch,
W*(ρ, sk, i, y) is true exactly when the tree i is enabled on y and some completed zero of that
tree in a successful sign has the same endpoint data e and the entire block J(i) equal to the
current block of y. The range of such zeros is a fixed set (over all signs and tables, earlier
paid misses included); it does not depend on y.

* `UpperRow R Hi`: for one row layout `R`, the enablement `enabled a y`, the endpoint/record
  data `e a y : E`, and the fixed zero range `zeros a ⊆ E × (J a → Ans)`. NAMED INPUT
  (`enabled_hi`, `e_hi`): both are determined by `y` on `Hi`, the data held fixed for the row:
  the common set (chains, coefficient classes, HT3 record) and the strictly higher blocks
  (§4.2: installation, the chain inverse and induction through the higher rows).
* `UpperRow.W a y := enabled a y ∧ (e a y, y ∘ block a) ∈ zeros a`.
* `W_congr` (eq. 3): if `Hi ⊆ F a` then `y = y'` on `F a` gives `W a y ↔ W a y'`.
* `mem_field`: the existential of `field` collapses, `a ∈ field F W x ↔ W a x`.
* `W_install`: if the block of `a` is outside `Hi`, then on `install x v` the witness is
  `enabled a x ∧ (e a x, v) ∈ zeros a`: the only dependence on the block is membership of v.
* `upperHi` for each row (`fixed`; `fixed ∪ top blocks`; `fixed ∪ top ∪ suffix blocks`) and
  `upperHi_*_le`: these lie in every `F a` of the row by the Layout fields `fixed_*`, `up_*`.
* `wstar L Ut Us Ub owner`: the `Witness` with the three W* and the owner predicate, which is a
  NAMED INPUT (it waits on the UpperLaw patch's (C)). `mem_field_top/suffix/branch`: the three
  upper fields of `mask` are exactly the W* tests.
* `law_wstar`: `law_rows` at the W* witness, from `FirstPasses`.

Not claimed: that the physical enablement and endpoints satisfy `enabled_hi`, `e_hi` (the
induction of §4.2 on the signer), that the zero range is the one of §3.2, or that W* is false
on a success cylinder.
-/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000

variable {D : Finset Query}

/-- One upper row's W* data. NAMED INPUT: `enabled_hi`, `e_hi`. -/
structure UpperRow {A : Type} (R : RowLayout D A) (Hi : Set D) where
  E : Type
  enabled : A → (D → Ans) → Prop
  e : A → (D → Ans) → E
  zeros : ∀ a, Set (E × (R.J a → Ans))
  enabled_hi : ∀ a (y y' : D → Ans), (∀ d ∈ Hi, y d = y' d) → (enabled a y ↔ enabled a y')
  e_hi : ∀ a (y y' : D → Ans), (∀ d ∈ Hi, y d = y' d) → e a y = e a y'

namespace UpperRow
variable {A : Type} [Fintype A] {R : RowLayout D A} {Hi : Set D} (U : UpperRow R Hi)

/-- W*: enabled, and a completed zero with the same e and the whole current block. -/
def W (a : A) (y : D → Ans) : Prop :=
  U.enabled a y ∧ (U.e a y, fun j => y (R.block a j)) ∈ U.zeros a

/-- Eq. (3): W* is constant on tables agreeing on F(a). -/
theorem W_congr (hHi : ∀ a, Hi ⊆ R.F a) {a : A} {y y' : D → Ans}
    (h : ∀ d ∈ R.F a, y d = y' d) : U.W a y ↔ U.W a y' := by
  have hh : ∀ d ∈ Hi, y d = y' d := fun d hd => h d (hHi a hd)
  have hb : (fun j => y (R.block a j)) = fun j => y' (R.block a j) :=
    funext fun j => h _ (R.own a j)
  unfold W
  rw [U.enabled_hi a y y' hh, U.e_hi a y y' hh, hb]

/-- The existential over extensions in `field` collapses to W* itself. -/
theorem mem_field (hHi : ∀ a, Hi ⊆ R.F a) (x : D → Ans) (a : A) :
    a ∈ field R.F U.W x ↔ U.W a x := by
  simp only [field, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, w⟩; exact (U.W_congr hHi hy).1 w
  · intro w; exact ⟨x, fun _ _ => rfl, w⟩

/-- On an installed block outside `Hi`, W* tests only membership of the block values. -/
theorem W_install {a : A} (hoff : ∀ j, R.block a j ∉ Hi) (x : D → Ans) (v : R.J a → Ans) :
    U.W a ((R.place a).install x v) ↔ U.enabled a x ∧ (U.e a x, v) ∈ U.zeros a := by
  have hh : ∀ d ∈ Hi, (R.place a).install x v d = x d := fun d hd =>
    install_off R a x v d fun j e => hoff j (e ▸ hd)
  have hb : (fun j => (R.place a).install x v (R.block a j)) = v :=
    funext fun j => (R.place a).fresh x v j
  unfold W
  rw [U.enabled_hi a _ x hh, U.e_hi a _ x hh, hb]

end UpperRow

/-- The blocks of a row, as a set of cells. -/
def RowLayout.cells {A : Type} (R : RowLayout D A) : Set D := {d | ∃ a j, R.block a j = d}

def upperHiTop (L : Layout D) : Set D := L.fixed
def upperHiSuffix (L : Layout D) : Set D := L.fixed ∪ L.top.cells
def upperHiBranch (L : Layout D) : Set D := L.fixed ∪ L.top.cells ∪ L.suffix.cells

theorem upperHiTop_le (L : Layout D) (t : Fin 412) : upperHiTop L ⊆ L.top.F t := L.fixed_top t

theorem upperHiSuffix_le (L : Layout D) (s : Tail) : upperHiSuffix L ⊆ L.suffix.F s := by
  rintro d (hd | ⟨t, j, rfl⟩)
  · exact L.fixed_suffix s hd
  · exact L.up_suffix s t j

theorem upperHiBranch_le (L : Layout D) (b : Branch) : upperHiBranch L ⊆ L.branch.F b := by
  rintro d ((hd | ⟨t, j, rfl⟩) | ⟨s, j, rfl⟩)
  · exact L.fixed_branch b hd
  · exact L.up_branch_top b t j
  · exact L.up_branch b s j

/-- The Witness of UpperLaw §4.1: W* on the three upper rows; the owner predicate is a NAMED
INPUT. -/
def wstar (L : Layout D) (Ut : UpperRow L.top (upperHiTop L))
    (Us : UpperRow L.suffix (upperHiSuffix L)) (Ub : UpperRow L.branch (upperHiBranch L))
    (owner : P → (D → Ans) → Prop) : Witness D :=
  ⟨Ut.W, Us.W, Ub.W, owner⟩

section
variable (L : Layout D) (Ut : UpperRow L.top (upperHiTop L))
    (Us : UpperRow L.suffix (upperHiSuffix L)) (Ub : UpperRow L.branch (upperHiBranch L))
    (owner : P → (D → Ans) → Prop) (x : D → Ans)

theorem mem_field_top (t : Fin 412) :
    t ∈ field L.top.F (wstar L Ut Us Ub owner).top x ↔ Ut.W t x :=
  Ut.mem_field (upperHiTop_le L) x t

theorem mem_field_suffix (s : Tail) :
    s ∈ field L.suffix.F (wstar L Ut Us Ub owner).suffix x ↔ Us.W s x :=
  Us.mem_field (upperHiSuffix_le L) x s

theorem mem_field_branch (b : Branch) :
    b ∈ field L.branch.F (wstar L Ut Us Ub owner).branch x ↔ Ub.W b x :=
  Ub.mem_field (upperHiBranch_le L) x b

/-- Eq. (3) for the leaf field at the W* witness: the clear test and the owner test are
constant on F(p), given the owner predicate is. -/
theorem clear_wstar (p : P) :
    clear L (wstar L Ut Us Ub owner) x p ↔
      ¬ Ub.W p.2 x ∧ ¬ Us.W p.2.2 x ∧ ¬ Ut.W p.2.2.2 x := by
  unfold clear
  rw [mem_field_branch, mem_field_suffix, mem_field_top]
end

/-- `law_rows` at the W* witness. Inputs per ρ, sk: the three `UpperRow`s and the owner
predicate (NAMED INPUT), and the first passes. -/
theorem law_wstar (L : SecretKey → Layout D)
    (Ut : Alias29.U2754.Images.RawTable → ∀ sk, UpperRow (L sk).top (upperHiTop (L sk)))
    (Us : Alias29.U2754.Images.RawTable → ∀ sk, UpperRow (L sk).suffix (upperHiSuffix (L sk)))
    (Ub : Alias29.U2754.Images.RawTable → ∀ sk, UpperRow (L sk).branch (upperHiBranch (L sk)))
    (owner : Alias29.U2754.Images.RawTable → SecretKey → P → (D → Ans) → Prop)
    (h : ∀ ρ ∈ support nu, FirstPasses L fun sk => wstar (L sk) (Ut ρ sk) (Us ρ sk) (Ub ρ sk) (owner ρ sk)) :
    Laws (avgKeys nu (original D))
      (productFail L fun ρ sk => wstar (L sk) (Ut ρ sk) (Us ρ sk) (Ub ρ sk) (owner ρ sk)) :=
  law_rows L _ h

end
end Uniform2752.Reuse.Mask
