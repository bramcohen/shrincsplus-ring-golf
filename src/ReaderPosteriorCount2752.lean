import ReaderConcreteKernel2752
import ReaderMeasureMask2752
import ReaderFocusedFoot2752
import ReaderPosteriorWeights2752
import Uniform2752NoncePaidBase

/-! Fiber counts for the shifted reader table. See ReaderPosteriorStatements2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

variable {B X S : Type} [Fintype B] [Fintype X] [Fintype S]
    {D : Finset Query} {ker : B → Tables D → X → ℚ}

/-- Sum the complete decoder fibers over the outputs with the requested projection. -/
theorem DecodedKernel.projected_count (dk : DecodedKernel ker)
    (b : B) (h : Tables D) (seed : X → S) (y : S) :
    (Fintype.card {s : Fin dk.N // seed (dk.dec b h s) = y} : ℚ) =
      (dk.N : ℚ) * ∑ x : {x : X // seed x = y}, ker b h x.val := by
  let partition :
      {s : Fin dk.N // seed (dk.dec b h s) = y} ≃
        Σ x : {x : X // seed x = y}, {s : Fin dk.N // dk.dec b h s = x.val} :=
    { toFun := fun s => ⟨⟨dk.dec b h s.val, s.property⟩, ⟨s.val, rfl⟩⟩
      invFun := fun x => ⟨x.2.val, by
        rw [x.2.property]
        exact x.1.property⟩
      left_inv := fun s => Subtype.ext rfl
      right_inv := by
        rintro ⟨⟨x, hx⟩, ⟨s, hs⟩⟩
        subst x
        rfl }
  rw [Fintype.card_congr partition, Fintype.card_sigma, Nat.cast_sum,
    Finset.mul_sum]
  simp only [dk.count]

/-- Uniform seed fibers and a permutation for each seed preserve the table count. -/
theorem DecodedKernel.shifted_table_count [Nonempty S] (dk : DecodedKernel ker)
    (b : B) (seed : X → S) (shift : S → Equiv.Perm (Tables D))
    (good : Tables D → Bool) (l : Bool)
    (marginal : ∀ h y,
      (Fintype.card {s : Fin dk.N // seed (dk.dec b h s) = y} : ℚ) =
        (dk.N : ℚ) / Fintype.card S) :
    Fintype.card {p : Tables D × Fin dk.N //
      good (shift (seed (dk.dec b p.1 p.2)) p.1) = l} =
      Fintype.card {h : Tables D // good h = l} * dk.N := by
  let partition :
      {p : Tables D × Fin dk.N // good (shift (seed (dk.dec b p.1 p.2)) p.1) = l} ≃
        Σ y : S, Σ h : {h : Tables D // good (shift y h) = l},
          {s : Fin dk.N // seed (dk.dec b h.val s) = y} :=
    { toFun := fun p =>
        ⟨seed (dk.dec b p.val.1 p.val.2), ⟨p.val.1, p.property⟩, ⟨p.val.2, rfl⟩⟩
      invFun := fun p => ⟨(p.2.1.val, p.2.2.val), by
        change good (shift (seed (dk.dec b p.2.1.val p.2.2.val)) p.2.1.val) = l
        rw [p.2.2.property]
        exact p.2.1.property⟩
      left_inv := fun p => Subtype.ext rfl
      right_inv := by
        rintro ⟨y, h, ⟨s, hs⟩⟩
        subst y
        rfl }
  have count (y : S) :
      Fintype.card {h : Tables D // good (shift y h) = l} =
        Fintype.card {h : Tables D // good h = l} :=
    Fintype.card_congr ((shift y).subtypeEquiv fun _ => Iff.rfl)
  apply Nat.cast_injective (R := ℚ)
  calc
    _ = ∑ y : S, ∑ h : {h : Tables D // good (shift y h) = l},
        (Fintype.card {s : Fin dk.N // seed (dk.dec b h.val s) = y} : ℚ) := by
      rw [Fintype.card_congr partition]
      simp_rw [Fintype.card_sigma, Nat.cast_sum]
    _ = _ := by
      have positive : (Fintype.card S : ℚ) ≠ 0 := by positivity
      simp only [marginal, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        count, Nat.cast_mul]
      field_simp [positive] <;> ring


open _root_.Alias29.Digest (Answer)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab)

/-- Use the normalized posterior product to build the finite decoder. -/
def posteriorDecoder
    {B S A K X : Type} [Fintype B] [Fintype S] [Fintype A] [Fintype K] [Fintype X]
    [Nonempty S] [Nonempty A] [Nonempty K] [Nonempty X] {D : Finset Query}
    (U : B → Tables D → S → Bool)
    (dec : B → Tables D → S → BitVec 256 → Option Answer)
    (words : B → Tables D → Salt × Message → BitVec 256) :
    DecodedKernel (fun b h (x : S × A × K × X × Option FibTab) =>
      posteriorProductWt (U b h) (dec b h) (words b h) x) :=
  mkDecodedKernel _
    (fun b h => posteriorProductWt_nonneg (U b h) (dec b h) (words b h))
    (fun b h => posteriorProductWt_sum_one (U b h) (dec b h) (words b h))

/-- Summing the existing seed-and-salt law over salts supplies the uniform
seed marginal at the original table. -/
theorem DecodedKernel.posterior_seed_card
    {B S A K X : Type} [Fintype B] [Fintype S] [Fintype A] [Fintype K] [Fintype X]
    [Nonempty S] [Nonempty A] [Nonempty K] [Nonempty X] {D : Finset Query}
    (U : B → Tables D → S → Bool)
    (dec : B → Tables D → S → BitVec 256 → Option Answer)
    (words : B → Tables D → Salt × Message → BitVec 256)
    (dk : DecodedKernel (fun b h (x : S × A × K × X × Option FibTab) =>
      posteriorProductWt (U b h) (dec b h) (words b h) x))
    (b : B) (h : Tables D) (y : S) :
    (Fintype.card {s : Fin dk.N // (dk.dec b h s).1 = y} : ℚ) =
      (dk.N : ℚ) / Fintype.card S := by
  let fiber : {x : S × A × K × X × Option FibTab // x.1 = y} ≃
      A × K × X × Option FibTab :=
    { toFun := fun x => x.val.2
      invFun := fun z => ⟨(y, z), rfl⟩
      left_inv := by rintro ⟨⟨s, z⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }
  let wt := posteriorProductWt (U b h) (dec b h) (words b h)
  have mass : (∑ x : {x : S × A × K × X × Option FibTab // x.1 = y}, wt x.val) =
      ∑ a : A, ∑ z : K × X × Option FibTab, wt (y, a, z) := by
    calc
      _ = ∑ p : A × (K × X × Option FibTab), wt (y, p) :=
        Fintype.sum_equiv fiber _ _ (by rintro ⟨⟨s, z⟩, rfl⟩; rfl)
      _ = _ := Fintype.sum_prod_type (fun p => wt (y, p))
  rw [dk.projected_count b h Prod.fst y]
  change (dk.N : ℚ) * (∑ x : {x : S × A × K × X × Option FibTab // x.1 = y}, wt x.val) = _
  rw [mass]
  have saltMass (a : A) : (∑ z : K × X × Option FibTab, wt (y, a, z)) =
      ((Fintype.card S : ℚ) * (Fintype.card A : ℚ))⁻¹ :=
    posteriorProductWt_seed_salt_mass (U b h) (dec b h) (words b h) y a
  simp_rw [saltMass, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hS : (Fintype.card S : ℚ) ≠ 0 := by positivity
  have hA : (Fintype.card A : ℚ) ≠ 0 := by positivity
  field_simp [hS, hA]

section RowFactors
open _root_.Alias29.U2752
open _root_.Alias29.U2754.Images (RawTable unpackCoefficients)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Uniform2752.Reader.Prep (Tags)
open Uniform2752.Reader.KernelMatch (rowBase oldEligible)

variable {J Z : Type} [Fintype Z] [DecidableEq J]
    (T : Tags J Z) (a : Adversary SignerLog.sub.sizes)
    (D : Finset Query) (R : Type) [Fintype R]

/-- Raw and coin tickets constitute the common row base. -/
abbrev PosteriorBase (a : Adversary SignerLog.sub.sizes) :=
  Tickets (rawMass unpackCoefficients) × Tickets (coinSample a).law.wt

theorem old_base_factor (F : J → Failures) (b : PosteriorBase a) (l : Bool) :
    Fintype.card {e : Rows T a D R //
      rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {t : Tickets T.p // decide (usable (F (T.key t.1))) = l} *
        (Fintype.card (Tables D) * Fintype.card R) := by
  let reindex :
      {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} ≃
        {t : Tickets T.p // decide (usable (F (T.key t.1))) = l} × Tables D × R :=
    { toFun := fun e => (⟨e.val.1, e.property.2⟩, e.val.2.2.1, e.val.2.2.2.2)
      invFun := fun e => ⟨(e.1.val, b.1, e.2.1, b.2, e.2.2), rfl, e.1.property⟩
      left_inv := by
        rintro ⟨⟨tag, raw, table, coin, slot⟩, base, elig⟩
        change (raw, coin) = b at base
        subst b
        rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr reindex, Fintype.card_prod, Fintype.card_prod]

theorem fresh_base_factor
    (test : RawTable → Tables D → R → Bool) (b : PosteriorBase a) (l : Bool) :
    Fintype.card {e : Rows T a D R //
      rowBase T a D R e = b ∧ test e.2.1.1 e.2.2.1 e.2.2.2.2 = l} =
      Fintype.card (Tickets T.p) *
        Fintype.card {p : Tables D × R // test b.1.1 p.1 p.2 = l} := by
  let reindex :
      {e : Rows T a D R //
        rowBase T a D R e = b ∧ test e.2.1.1 e.2.2.1 e.2.2.2.2 = l} ≃
        Tickets T.p × {p : Tables D × R // test b.1.1 p.1 p.2 = l} :=
    { toFun := fun e => (e.val.1, ⟨(e.val.2.2.1, e.val.2.2.2.2), by
        have raw := congrArg (fun z : PosteriorBase a => z.1.1) e.property.1
        change e.val.2.1.1 = b.1.1 at raw
        change test b.1.1 e.val.2.2.1 e.val.2.2.2.2 = l
        rw [← raw]
        exact e.property.2⟩)
      invFun := fun e => ⟨(e.1, b.1, e.2.val.1, b.2, e.2.val.2), rfl, e.2.property⟩
      left_inv := by
        rintro ⟨⟨tag, raw, table, coin, slot⟩, base, elig⟩
        change (raw, coin) = b at base
        subst b
        rfl
      right_inv := by
        rintro ⟨tag, ⟨⟨table, slot⟩, elig⟩⟩
        rfl }
  rw [Fintype.card_congr reindex, Fintype.card_prod]

/-- The uniform table marginal is unchanged by the presentation of the index type. -/
theorem tickets_uniform_right_equiv {J' I Y : Type}
    [Fintype J'] [Fintype I] [Fintype Y] [Nonempty Y]
    (e : J' ≃ I × Y) (p : I → ℚ)
    (nonneg : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (w : J' → ℚ) (shape : ∀ j, w j = p (e j).1 / Fintype.card Y)
    (good : Y → Bool) (l : Bool) :
    Fintype.card {t : Tickets w // good (e t.1).2 = l} * Fintype.card Y =
      Fintype.card (Tickets w) * Fintype.card {y : Y // good y = l} := by
  have hy : (Fintype.card Y : ℚ) ≠ 0 := by positivity
  have w_nn (z : J') : 0 ≤ w z := by
    rw [shape]
    exact div_nonneg (nonneg _) (by positivity)
  have full_sum (i : I) : (∑ _ : Y, p i / (Fintype.card Y : ℚ)) = p i := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    field_simp [hy] <;> ring
  have w_one : (∑ z : J', w z) = 1 := by
    simp_rw [shape]
    rw [Equiv.sum_comp e (fun z : I × Y => p z.1 / Fintype.card Y),
      Fintype.sum_prod_type]
    simpa only [full_sum] using one
  let reindex :
      {t : Tickets w // good (e t.1).2 = l} ≃
        Σ z : {z : J' // good (e z).2 = l}, Fin (copies w z.val) :=
    { toFun := fun t => ⟨⟨t.val.1, t.property⟩, t.val.2⟩
      invFun := fun x => ⟨⟨x.1.val, x.2⟩, x.1.property⟩
      left_inv := by rintro ⟨⟨z, t⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨z, h⟩, t⟩; rfl }
  let selectedIndex : {z : J' // good (e z).2 = l} ≃ I × {y : Y // good y = l} :=
    { toFun := fun z => ((e z.val).1, ⟨(e z.val).2, z.property⟩)
      invFun := fun z => ⟨e.symm (z.1, z.2.val), by
        rw [e.apply_symm_apply]
        exact z.2.property⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.val)
      right_inv := by
        rintro ⟨i, ⟨y, h⟩⟩
        apply Prod.ext
        · exact congrArg Prod.fst (e.apply_symm_apply (i,y))
        · exact Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (i,y))) }
  have count : (Fintype.card {t : Tickets w // good (e t.1).2 = l} : ℚ) =
      ∑ i : I, ∑ _ : {y : Y // good y = l}, p i / Fintype.card Y * scale w := by
    rw [Fintype.card_congr reindex, Fintype.card_sigma, Nat.cast_sum]
    simp only [Fintype.card_fin, copies_cast w w_nn, shape]
    rw [← Fintype.sum_prod_type]
    exact Equiv.sum_comp selectedIndex
      (fun z : I × {y : Y // good y = l} => p z.1 / Fintype.card Y * scale w)
  have selected (i : I) :
      (∑ _ : {y : Y // good y = l}, p i / Fintype.card Y * (scale w : ℚ)) =
        ((Fintype.card {y : Y // good y = l} : ℚ) /
          Fintype.card Y * scale w) * p i := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  apply Nat.cast_injective (R := ℚ)
  simp only [Nat.cast_mul, count, tickets_card w w_nn w_one]
  simp_rw [selected, ← Finset.mul_sum, one, mul_one]
  field_simp [hy] <;> ring

theorem tickets_uniform_right {I Y : Type} [Fintype I] [Fintype Y] [Nonempty Y]
    (p : I → ℚ) (nonneg : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (good : Y → Bool) (l : Bool) :
    let w : I × Y → ℚ := fun z => p z.1 / Fintype.card Y
    Fintype.card {t : Tickets w // good t.1.2 = l} * Fintype.card Y =
      Fintype.card (Tickets w) * Fintype.card {y : Y // good y = l} :=
  tickets_uniform_right_equiv (Equiv.refl _) p nonneg one _ (fun _ => rfl) good l

open Uniform2752.Reader.Prep (Root)
open Uniform2752.Reader.ForwardLeaves (forwardLeaves)
open Uniform2752.Reuse.Mask.LogRows (Calls)

private theorem rawSecret_prior (r : RawTable) (sk : SecretKey) :
    Root.prior unpackCoefficients (r, sk) =
      rawMass unpackCoefficients r / Fintype.card SecretKey := by
  have layouts : (univ.image unpackCoefficients).Nonempty :=
    ⟨unpackCoefficients r, mem_image_of_mem unpackCoefficients (mem_univ r)⟩
  have fiber : (univ.filter fun z => unpackCoefficients z = unpackCoefficients r).Nonempty :=
    ⟨r, mem_filter.mpr ⟨mem_univ r, rfl⟩⟩
  have hl : ((univ.image unpackCoefficients).card : ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr layouts).ne'
  have hf : ((univ.filter fun z => unpackCoefficients z = unpackCoefficients r).card : ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr fiber).ne'
  have hs : (Fintype.card SecretKey : ℚ) ≠ 0 := by positivity
  unfold Root.prior Root.layouts Root.fibre rawMass
  field_simp [hl, hf, hs] <;> ring

/-- The table in the forward leaf is uniform independently of its raw and secret fields. -/
theorem forward_ticket_table_count (D : Finset Query)
    (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (C : Calls D)
    (good : Tables D → Bool) (l : Bool) :
    let L := (forwardLeaves D hb C).2.2
    Fintype.card {t : Tickets L.p // good (L.key t.1).2.2 = l} *
      Fintype.card (Tables D) =
      Fintype.card (Tickets L.p) *
        Fintype.card {y : Tables D // good y = l} := by
  let I := (RawTable × SecretKey) × Unit
  let p : I → ℚ := fun z => Root.prior unpackCoefficients z.1
  let index : (forwardLeaves D hb C).1 ≃ I × Tables D :=
    { toFun := fun z => ((z.1, z.2.1), z.2.2)
      invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have mass : ∑ z : I, p z = 1 := by
    have at_raw (r : RawTable) :
        (∑ sk : SecretKey, Root.prior unpackCoefficients (r, sk)) =
          rawMass unpackCoefficients r := by
      have hc : (Fintype.card SecretKey : ℚ) ≠ 0 := by positivity
      simp only [rawSecret_prior, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hc] <;> ring
    change (∑ z : (RawTable × SecretKey) × Unit, Root.prior unpackCoefficients z.1) = 1
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, nsmul_eq_mul,
      Nat.cast_one, one_mul]
    rw [Fintype.sum_prod_type]
    simp only [at_raw, raw_one]
  refine tickets_uniform_right_equiv index p
    (fun z => (Root.prior_pos unpackCoefficients z.1).le) mass
    (forwardLeaves D hb C).2.2.p ?_ good l
  intro z
  change Root.prior unpackCoefficients z.1 * 1 * (1 / (Fintype.card (Tables D) : ℚ)) =
    Root.prior unpackCoefficients z.1 / (Fintype.card (Tables D) : ℚ)
  ring

open Uniform2752.Reader.Prep (Draw Leaves)
open Uniform2752.Reader.ForwardLeaves (tagInputs2752)
open Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀ at_key)
open _root_.Alias29.U2754.Images (Bank)

/-- The old tag eligibility count on the forward rows with a fixed raw and coin base. -/
theorem forward_old_base_card
    (D : Finset Query) (hb : Bank.book ⊆ D) (C : Calls D)
    (sel : (forwardLeaves D hb C).2.2.LiveLeaf
      (fun k => usable (Uniform2752.Reuse.Mask.LogRows.failure hb C k)) → Draw)
    (a : Adversary SignerLog.sub.sizes) (R : Type) [Fintype R]
    (b : PosteriorBase a) (l : Bool) :
    let T := (tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel).T
    Fintype.card {e : Rows T a D R //
      rowBase T a D R e = b ∧ oldEligible (Uniform2752.Reuse.Mask.LogRows.failure hb C) T a D R e = l} =
      Fintype.card (Tickets T.p) *
        Fintype.card {h : Tables D // decide (usable (Uniform2752.Reuse.Mask.LogRows.decisions hb C h)) = l} *
        Fintype.card R := by
  let T := (tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
    (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel).T
  let L := (forwardLeaves D hb C).2.2
  let bit := fun h : Tables D => decide (usable (Uniform2752.Reuse.Mask.LogRows.decisions hb C h))
  change Fintype.card {e : Rows T a D R //
      rowBase T a D R e = b ∧ oldEligible (Uniform2752.Reuse.Mask.LogRows.failure hb C) T a D R e = l} =
    Fintype.card (Tickets T.p) * Fintype.card {h : Tables D // bit h = l} * Fintype.card R
  have bit_eq (t : Tickets T.p) :
      decide (usable (Uniform2752.Reuse.Mask.LogRows.failure hb C (T.key t.1))) = bit (L.key t.1).2.2 := by
    change decide (usable (Uniform2752.Reuse.Mask.LogRows.failure hb C (L.key t.1))) = bit (L.key t.1).2.2
    generalize L.key t.1 = k
    obtain ⟨raw, secret, h⟩ := k
    unfold bit
    rw [at_key]
  let reindex :
      {t : Tickets T.p // decide (usable (Uniform2752.Reuse.Mask.LogRows.failure hb C (T.key t.1))) = l} ≃
        {t : Tickets L.p // bit (L.key t.1).2.2 = l} :=
    (Equiv.refl (Tickets T.p)).subtypeEquiv (fun t => by
      change decide (usable (Uniform2752.Reuse.Mask.LogRows.failure hb C (T.key t.1))) = l ↔ bit (L.key t.1).2.2 = l
      rw [bit_eq])
  rw [old_base_factor, ← Nat.mul_assoc, Fintype.card_congr reindex]
  exact congrArg (fun n : ℕ => n * Fintype.card R)
    (forward_ticket_table_count D hb C bit l)

/-- Eq. (2) on the reader rows, given the decoder's uniform seed marginal. -/
theorem fresh_decoded_base_card [Nonempty S]
    {kernel : RawTable → Tables D → X → ℚ} (dk : DecodedKernel kernel)
    (seed : X → S) (shift : S → Equiv.Perm (Tables D))
    (good : Tables D → Bool)
    (marginal : ∀ raw h y,
      (Fintype.card {s : Fin dk.N // seed (dk.dec raw h s) = y} : ℚ) =
        (dk.N : ℚ) / Fintype.card S)
    (b : PosteriorBase a) (l : Bool) :
    Fintype.card {e : Rows T a D (Fin dk.N) //
      rowBase T a D (Fin dk.N) e = b ∧
      good (shift (seed (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2)) e.2.2.1) = l} =
      Fintype.card (Tickets T.p) * Fintype.card {h : Tables D // good h = l} * dk.N := by
  rw [fresh_base_factor T a D (Fin dk.N)
    (fun r h s => good (shift (seed (dk.dec r h s)) h)) b l,
    dk.shifted_table_count b.1.1 seed shift good l (marginal b.1.1), Nat.mul_assoc]

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2752.Reader.SourceObservation (stripPrefix)

/-- Reserving prefix tape multiplies each base fiber by the prefix cardinality. -/
theorem prefixed_base_factor (Q : ℕ) (f : Rows T a D R → Bool)
    (b : PosteriorBase a) (l : Bool) :
    Fintype.card {e : Rows T a D (Tp (min 4 (Q - 2)) × R) //
      rowBase T a D (Tp (min 4 (Q - 2)) × R) e = b ∧
      f (stripPrefix T a D Q R e).1 = l} =
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ f e = l} *
        Fintype.card (Tp (min 4 (Q - 2))) := by
  let split := stripPrefix T a D Q R
  let reindex :
      {e : Rows T a D (Tp (min 4 (Q - 2)) × R) //
        rowBase T a D (Tp (min 4 (Q - 2)) × R) e = b ∧ f (split e).1 = l} ≃
      {e : Rows T a D R // rowBase T a D R e = b ∧ f e = l} ×
        Tp (min 4 (Q - 2)) :=
    { toFun := fun z => (⟨(split z.val).1, z.property⟩, (split z.val).2)
      invFun := fun p => ⟨split.symm (p.1.val, p.2), by
        change rowBase T a D R (split (split.symm (p.1.val, p.2))).1 = b ∧
          f (split (split.symm (p.1.val, p.2))).1 = l
        rw [split.apply_symm_apply]
        exact p.1.property⟩
      left_inv := fun z => Subtype.ext (split.symm_apply_apply z.val)
      right_inv := by
        rintro ⟨⟨r, hr⟩, tape⟩
        apply Prod.ext
        · exact Subtype.ext (congrArg Prod.fst (split.apply_symm_apply (r,tape)))
        · exact congrArg Prod.snd (split.apply_symm_apply (r,tape)) }
  rw [Fintype.card_congr reindex, Fintype.card_prod]

theorem same_prefixed_of_same (Q : ℕ) (F : J → Failures)
    (fresh : Rows T a D R → Bool) (b : PosteriorBase a) (l : Bool)
    (same :
      Fintype.card {e : Rows T a D R //
        rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {e : Rows T a D R //
        rowBase T a D R e = b ∧ fresh e = l}) :
    Fintype.card {e : Rows T a D (Tp (min 4 (Q - 2)) × R) //
      rowBase T a D (Tp (min 4 (Q - 2)) × R) e = b ∧
      oldEligible F T a D (Tp (min 4 (Q - 2)) × R) e = l} =
    Fintype.card {e : Rows T a D (Tp (min 4 (Q - 2)) × R) //
      rowBase T a D (Tp (min 4 (Q - 2)) × R) e = b ∧ fresh (stripPrefix T a D Q R e).1 = l} := by
  change Fintype.card {e : Rows T a D (Tp (min 4 (Q - 2)) × R) //
      rowBase T a D (Tp (min 4 (Q - 2)) × R) e = b ∧
      oldEligible F T a D R (stripPrefix T a D Q R e).1 = l} = _
  rw [prefixed_base_factor, prefixed_base_factor, same]


open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.Prep.Measure (Policy)
open Uniform2752.Reader.Prep.Measure.Owner (zeroExit)
open Uniform2752.Reader.FocusedOwner (E)
open Uniform2752.Reader.FocusedFoot (focusedCalls focusedFoot focused_replace focusedFoot_same)
open Uniform2752.Reuse.Mask.LogRows (Replacement decisions failure)

def paidFootPolicy {D : Finset Query} (hb : Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) : Policy D :=
  ⟨hb, paidBase hb input, zeroExit, focusedEntry input, fun _ => False⟩

theorem paidFootPolicy_calls {D : Finset Query} (hb : Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    let policy := paidFootPolicy hb input
    focusedCalls E policy.retry policy.entry policy.calls = paidBase hb input := rfl

/-- Agreement on the installed paid footprint preserves the failure mask and the footprint. -/
theorem paid_replacement {D : Finset Query} (hb : Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (x y : Tables D)
    (same : ∀ d, focusedFoot (paidFootPolicy hb input) E x d → x d = y d) :
    Replacement hb (paidBase hb input) x y ∧
      focusedFoot (paidFootPolicy hb input) E x = focusedFoot (paidFootPolicy hb input) E y := by
  have repl := focused_replace (paidFootPolicy hb input) E x y same
  rw [paidFootPolicy_calls hb input] at repl
  exact ⟨repl, focusedFoot_same (paidFootPolicy hb input) E x y same⟩

theorem paid_failure_eq {D : Finset Query} (hb : Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (x y : Tables D)
    (same : ∀ d, focusedFoot (paidFootPolicy hb input) E x d → x d = y d)
    (r r' : RawTable) (sk sk' : SecretKey) :
    failure hb (paidBase hb input) (r, sk, x) =
      failure hb (paidBase hb input) (r', sk', y) :=
  (paid_replacement hb input x y same).1.same_failure r r' sk sk'

/-- The constant paid-call tag wrappers and a uniformly decoded shift give
the same eligibility count for each raw and coin base, at either bit. -/
theorem paid_decoded_same [Nonempty S]
    (D : Finset Query) (hb : Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (sel : (forwardLeaves D hb (paidBase hb input)).2.2.LiveLeaf
      (fun k => usable (failure hb (paidBase hb input) k)) → Draw)
    (a : Adversary SignerLog.sub.sizes)
    {kernel : RawTable → Tables D → X → ℚ} (dk : DecodedKernel kernel)
    (seed : X → S) (shift : S → Equiv.Perm (Tables D))
    (marginal : ∀ raw h y,
      (Fintype.card {s : Fin dk.N // seed (dk.dec raw h s) = y} : ℚ) =
        (dk.N : ℚ) / Fintype.card S)
    (b : PosteriorBase a) (l : Bool) :
    let C := paidBase hb input
    let T := (tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel).T
    Fintype.card {e : Rows T a D (Fin dk.N) //
      rowBase T a D (Fin dk.N) e = b ∧ oldEligible (failure hb C) T a D (Fin dk.N) e = l} =
    Fintype.card {e : Rows T a D (Fin dk.N) //
      rowBase T a D (Fin dk.N) e = b ∧
      decide (usable (decisions hb C
        (shift (seed (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2)) e.2.2.1))) = l} := by
  let C := paidBase hb input
  let T := (tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
    (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel).T
  let good := fun h : Tables D => decide (usable (decisions hb C h))
  exact (forward_old_base_card D hb C sel a (Fin dk.N) b l).trans
    (fresh_decoded_base_card T a D dk seed shift good marginal b l).symm

end RowFactors

#print axioms DecodedKernel.projected_count
#print axioms DecodedKernel.posterior_seed_card
#print axioms DecodedKernel.shifted_table_count
#print axioms old_base_factor
#print axioms fresh_base_factor
#print axioms tickets_uniform_right
#print axioms forward_ticket_table_count
#print axioms forward_old_base_card
#print axioms fresh_decoded_base_card
#print axioms prefixed_base_factor
#print axioms same_prefixed_of_same
#print axioms paid_replacement
#print axioms paid_failure_eq
#print axioms paid_decoded_same
end
end Uniform2752.Reader.ConcreteKernel
