import Uniform2752MaskRows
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
structure UpperRow {A : Type} (R : RowLayout D A) (Hi : Set D) where
 E : Type
 enabled : A → (D → Ans) → Prop
 e : A → (D → Ans) → E
 zeros : ∀ a, Set (E × (R.J a → Ans))
 enabled_hi : ∀ a (y y' : D → Ans), (∀ d ∈ Hi, y d = y' d) → (enabled a y ↔ enabled a y')
 e_hi : ∀ a (y y' : D → Ans), (∀ d ∈ Hi, y d = y' d) → e a y = e a y'
namespace UpperRow
variable {A : Type} [Fintype A] {R : RowLayout D A} {Hi : Set D} (U : UpperRow R Hi)
def W (a : A) (y : D → Ans) : Prop :=
 U.enabled a y ∧ (U.e a y, fun j => y (R.block a j)) ∈ U.zeros a
theorem W_congr (hHi : ∀ a, Hi ⊆ R.F a) {a : A} {y y' : D → Ans}
  (h : ∀ d ∈ R.F a, y d = y' d) : U.W a y ↔ U.W a y' := by
 have hh : ∀ d ∈ Hi, y d = y' d := fun d hd => h d (hHi a hd)
 have hb : (fun j => y (R.block a j)) = fun j => y' (R.block a j) :=
  funext fun j => h _ (R.own a j)
 unfold W
 rw [U.enabled_hi a y y' hh, U.e_hi a y y' hh, hb]
theorem mem_field (hHi : ∀ a, Hi ⊆ R.F a) (x : D → Ans) (a : A) :
  a ∈ field R.F U.W x ↔ U.W a x := by
 simp only [field, Finset.mem_filter, Finset.mem_univ, true_and]
 constructor
 · rintro ⟨y, hy, w⟩; exact (U.W_congr hHi hy).1 w
 · intro w; exact ⟨x, fun _ _ => rfl, w⟩
theorem W_install {a : A} (hoff : ∀ j, R.block a j ∉ Hi) (x : D → Ans) (v : R.J a → Ans) :
  U.W a ((R.place a).install x v) ↔ U.enabled a x ∧ (U.e a x, v) ∈ U.zeros a := by
 have hh : ∀ d ∈ Hi, (R.place a).install x v d = x d := fun d hd =>
  install_off R a x v d fun j e => hoff j (e ▸ hd)
 have hb : (fun j => (R.place a).install x v (R.block a j)) = v :=
  funext fun j => (R.place a).fresh x v j
 unfold W
 rw [U.enabled_hi a _ x hh, U.e_hi a _ x hh, hb]
end UpperRow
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
theorem clear_wstar (p : P) :
  clear L (wstar L Ut Us Ub owner) x p ↔
   ¬ Ub.W p.2 x ∧ ¬ Us.W p.2.2 x ∧ ¬ Ut.W p.2.2.2 x := by
 unfold clear
 rw [mem_field_branch, mem_field_suffix, mem_field_top]
end
#print axioms UpperRow.W_congr
#print axioms UpperRow.mem_field
#print axioms UpperRow.W_install
#print axioms upperHiBranch_le
#print axioms mem_field_branch
#print axioms clear_wstar
end
end Uniform2752.Reuse.Mask
