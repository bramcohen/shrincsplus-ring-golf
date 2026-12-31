import Uniform2752FinalPTops2752
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000
variable {D : Finset Query}
def readCells (L : Layout D) : Set D :=
 {d | (∃ t, d ∈ L.top.F t) ∨ (∃ s, d ∈ L.suffix.F s) ∨ (∃ b, d ∈ L.branch.F b) ∨
   (∃ p, d ∈ L.leaf.F p)}
theorem field_eq_of_agree {A : Type} [Fintype A] (F : A → Set D) (W : A → (D → Ans) → Prop)
  {x x' : D → Ans} (h : ∀ a, ∀ d ∈ F a, x d = x' d) : field F W x = field F W x' := by
 ext a
 exact field_congr (h a)
theorem mask_eq_of_agree (L : Layout D) (W : Witness D) {x x' : D → Ans}
  (h : ∀ d ∈ readCells L, x d = x' d) :
  (⟨leafField L W x, field L.branch.F W.branch x, field L.suffix.F W.suffix x,
    field L.top.F W.top x⟩ : Failures) =
  ⟨leafField L W x', field L.branch.F W.branch x', field L.suffix.F W.suffix x',
    field L.top.F W.top x'⟩ := by
 have ht : field L.top.F W.top x = field L.top.F W.top x' :=
  field_eq_of_agree _ _ fun t d hd => h d (Or.inl ⟨t, hd⟩)
 have hs : field L.suffix.F W.suffix x = field L.suffix.F W.suffix x' :=
  field_eq_of_agree _ _ fun s d hd => h d (Or.inr (Or.inl ⟨s, hd⟩))
 have hb : field L.branch.F W.branch x = field L.branch.F W.branch x' :=
  field_eq_of_agree _ _ fun b d hd => h d (Or.inr (Or.inr (Or.inl ⟨b, hd⟩)))
 have hl : leafField L W x = leafField L W x' := by
  have hp : ∀ p, ∀ d ∈ L.leaf.F p, x d = x' d :=
   fun p d hd => h d (Or.inr (Or.inr (Or.inr ⟨p, hd⟩)))
  unfold leafField
  refine Finset.filter_congr fun p _ => and_congr ?_ ?_
  · unfold clear; rw [hb, hs, ht]
  · exact ⟨fun ⟨y, hy, w⟩ => ⟨y, fun d hd => (hy d hd).trans (hp p d hd), w⟩,
     fun ⟨y, hy, w⟩ => ⟨y, fun d hd => (hy d hd).trans (hp p d hd).symm, w⟩⟩
 rw [hl, hb, hs, ht]
variable {K : Type} (keyRec : SecretKey → K)
 (Ut : K → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
 (Us : K → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
 (Ub : K → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
 (Uo : K → OwnerRow (layoutDeep D))
def W2752rec : Alias29.U2754.Images.RawTable → SecretKey → Witness D :=
 W2752 (fun _ sk => Ut (keyRec sk)) (fun _ sk => Us (keyRec sk)) (fun _ sk => Ub (keyRec sk))
  (fun _ sk => Uo (keyRec sk))
theorem productFail_rec_congr {z z' : Alias29.U2754.Images.RawTable × Seed D}
  (hk : keyRec z.2.1 = keyRec z'.2.1)
  (hx : ∀ d ∈ readCells (layoutDeep D), z.2.2 d = z'.2.2 d) :
  productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) z =
   productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) z' := by
 obtain ⟨ρ, sk, x⟩ := z
 obtain ⟨ρ', sk', x'⟩ := z'
 simp only at hk hx
 show mask (L2752 D) (W2752rec keyRec Ut Us Ub Uo ρ) (sk, x) =
  mask (L2752 D) (W2752rec keyRec Ut Us Ub Uo ρ') (sk', x')
 unfold mask
 have hW : W2752rec keyRec Ut Us Ub Uo ρ sk = W2752rec keyRec Ut Us Ub Uo ρ' sk' := by
  simp only [W2752rec, W2752, hk]
 rw [hW]
 exact mask_eq_of_agree _ _ hx
structure RecordMap (D : Finset Query) (K B : Type) (keyRec : SecretKey → K) where
 recB : Alias29.U2754.Images.RawTable × Seed D → B
 rec_key : ∀ z z', recB z = recB z' → keyRec z.2.1 = keyRec z'.2.1
 rec_cells : ∀ z z', recB z = recB z' → ∀ d ∈ readCells (layoutDeep D), z.2.2 d = z'.2.2 d
theorem mask_measurable {B : Type} (R : RecordMap D K B keyRec) :
  ∃ g : B → Failures, ∀ z,
    productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) z = g (R.recB z) := by
 refine ⟨fun b => @dite _ (∃ z, R.recB z = b) (Classical.propDecidable _)
  (fun h => productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) h.choose)
  (fun _ => ⟨∅, ∅, ∅, ∅⟩), fun z => ?_⟩
 have h : ∃ z', R.recB z' = R.recB z := ⟨z, rfl⟩
 beta_reduce
 rw [@dif_pos _ (Classical.propDecidable _) h]
 have e := h.choose_spec
 exact productFail_rec_congr keyRec Ut Us Ub Uo (R.rec_key _ _ e.symm) (R.rec_cells _ _ e.symm)
theorem usable_measurable {B : Type} (R : RecordMap D K B keyRec) :
  ∃ g : B → Prop, ∀ z,
    usable (productFail (L2752 D) (W2752rec keyRec Ut Us Ub Uo) z) ↔ g (R.recB z) := by
 obtain ⟨g, hg⟩ := mask_measurable keyRec Ut Us Ub Uo R
 exact ⟨fun b => usable (g b), fun z => by rw [hg z]⟩
#print axioms productFail_rec_congr
#print axioms mask_measurable
#print axioms usable_measurable
end
end Uniform2752.Reuse.Mask
