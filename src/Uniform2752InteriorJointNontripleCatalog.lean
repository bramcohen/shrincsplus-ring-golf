import Uniform2752InteriorJointHRefLevels
import Uniform2752InteriorJointFrontRead
import Uniform2752InteriorBandGridBill
import Uniform2752InteriorBandEncoded
import Uniform2752InteriorBandProfileCol
import Uniform2752InteriorFoldSieveCells

/-! JointNontripleCatalog2752 (`M6`, JointHRefSoundness2752 §2.3). The
nontriple branch of the first payment: a catalog whose profiles lie in one
near class `z1` is paid at the first rate by the nontriple `upperRef` row.

Hypotheses of `firstNontriple` and what discharges them:
* `hEnc`, `hHyp`, `hSupp`: the encoding, the selection hypothesis and the
  support of the catalog menu, as for `Catalog.grid_bill`.
* `hNear`: every profile is in near class `z1`.
* `hLive`: every arc of a profile is live at the first slot.
* `hG`, `hK`, `hDen`: the gaps, the list length and the denominator of each
  profile are the ones the reference sieve uses.
* `hRoom`: `required K q S ≤ 8 (q - |S|)` for every profile, the room that
  `small` needs to return a tail (`menuRoom` for a live trace).
The premise `live` of `Batch.grid_item` is not an input: `required` is zero
when no arc is missing (`required_zero`). -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset BandSites Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSieveShortRef (capsOf)
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The near column of a profile. -/
def nearCol (S : Finset Arc) : ℕ := Profile.tag Direct.near S

theorem firstClass_col_mem {k j : ℕ} {S : Finset Arc}
    (hLive : ∀ a ∈ S, 7 - k ≤ j + 1 + a.1.val) :
    min (6 - k - j) 2 ≤ (Profile.early S).val ∧
      Profile.col S = 7 * (Profile.early S).val + nearCol S := by
  refine ⟨?_, rfl⟩
  have := (Profile.early_iff S ⟨min (6 - k - j) 2, by omega⟩).mpr fun x hx => by
    have := hLive x hx
    show min (6 - k - j) 2 ≤ x.1.val
    omega
  exact this

theorem required_zero (K : ℕ → ℕ) {q : ℕ} (hq : q ≤ 28) {A : Finset Arc} (v : Profile.Valid A)
    (hm : (missing A).card = 0) : Small.FirstLists.required K q A = 0 := by
  have key := Small.FirstLists.required_le K hq v
  have hg : gaps A = ∅ := card_eq_zero.mp (by rw [gaps_card, hm])
  rw [hg] at key
  have d0 : demand K q (fun h => (resid h ∅).card) = 0 := by
    unfold demand
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun h _ => ?_)
    have c0 : (resid h ∅).card = 0 := by
      have := card_resid_le h ∅
      simpa using this
    dsimp only
    rw [c0, Nat.zero_sub, Nat.zero_add]
    have := Nat.two_pow_pos h
    exact Nat.le_zero.mpr (Nat.div_eq_of_lt (by omega))
  omega

/-! ### Sums of prices -/

theorem charge_sum {n : ℕ} (s : Finset ℕ) (k : Uniform2752InteriorBandSieveShortRef.BinKey)
    (R : Finset Arc) (g : Fin n → Fin 3) (v : ℕ → ℚ) :
    charge k R g (∑ f ∈ s, v f) = ∑ f ∈ s, charge k R g (v f) := by
  unfold charge
  split
  · rfl
  · simp

/-- `Prices q i` summing `hrefPrices` over the early columns `f ≥ min first 2`. -/
def classPrices (q R first : ℕ) (caps : List ℕ) (z1 h i : ℕ) : Prices q i where
  short k := ∑ f ∈ (range 3).filter (fun f => min first 2 ≤ f),
    (hrefPrices q R caps (7 * f + z1) h i).short k
  long gk low := ∑ f ∈ (range 3).filter (fun f => min first 2 ≤ f),
    (hrefPrices q R caps (7 * f + z1) h i).long gk low
  short_nn k hk := sum_nonneg fun f _ => (hrefPrices q R caps (7 * f + z1) h i).short_nn k hk
  long_nn gk hgk low := sum_nonneg fun f _ =>
    (hrefPrices q R caps (7 * f + z1) h i).long_nn gk hgk low
  stop gk hgk low hgt := sum_eq_zero fun f _ =>
    (hrefPrices q R caps (7 * f + z1) h i).stop gk hgk low hgt

section
variable (q R first : ℕ) (caps : List ℕ) (z1 h i : ℕ)

theorem classPrices_rate (S : Finset Arc) (g : Fin i → Fin 3) :
    (classPrices q R first caps z1 h i).rate S g =
      ∑ f ∈ (range 3).filter (fun f => min first 2 ≤ f),
        (hrefPrices q R caps (7 * f + z1) h i).rate S g := by
  unfold Prices.rate shortRate longRate
  simp only [classPrices, charge_sum, mul_sum]
  rw [sum_comm, ← sum_add_distrib]

theorem classPrices_bill :
    (classPrices q R first caps z1 h i).bill =
      ∑ f ∈ (range 3).filter (fun f => min first 2 ≤ f),
        (hrefPrices q R caps (7 * f + z1) h i).bill := by
  unfold Prices.bill
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) sum_add_distrib.symm
  · simp only [classPrices, mul_sum]
    exact sum_comm
  · unfold longBill
    simp only [classPrices, mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun gk _ => ?_
    exact sum_comm

/-- The nontriple row: the early-column sum of `HRef` at `h` is at most the
`sieveRef` entry, which takes the maximum over `h ≤ 7`. -/
theorem class_le_upper (K : ℕ → ℕ) (hz1 : z1 < 7) (hh : h ≤ 7) :
    ∑ f ∈ (range 3).filter (fun f => min first 2 ≤ f), HRef q R (capsOf q K) h (7 * f + z1) ≤
      (upperRef q R first false K).getD z1 0 := by
  have m3 : min first 2 < 3 := by omega
  have row : (upperRef q R first false K).getD z1 0 =
      ((List.range (CUT + 1)).map fun h =>
        ((List.range 3).map fun f =>
          if min first 2 ≤ f then HRef q R (capsOf q K) h (7 * f + z1) else 0).sum).foldl max 0 := by
    unfold upperRef sieveRef
    simp only [Bool.false_eq_true, if_false, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range m3, List.getElem?_range hz1, Option.map_some, Option.getD_some]
  rw [row]
  have mem : h ∈ List.range (CUT + 1) := List.mem_range.mpr (by unfold CUT; omega)
  have := Uniform2752InteriorBandSieveBound.le_foldl_max (fun h =>
    ((List.range 3).map fun f =>
      if min first 2 ≤ f then HRef q R (capsOf q K) h (7 * f + z1) else 0).sum) _ 0 h mem
  refine le_trans (le_of_eq ?_) this
  rw [list_sum_range, sum_filter]

end

section
open Family

variable {ι : Type} [Fintype ι] {n : ℕ}

theorem den_cast {c k : ℕ} (h8 : ∀ j < k, 8 * j < c) :
    Small.denominator c k = ((∏ j ∈ range k, (c - 8 * j) : ℕ) : ℚ) := by
  unfold Small.denominator
  push_cast
  refine prod_congr rfl fun j hj => ?_
  have := h8 j (mem_range.mp hj)
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- `M6`: the nontriple first payment. -/
theorem firstNontriple
    {g : Family ι} {w : Columns.Target} {J : Finset ι} {x : ι → Arc}
    {a : Small.FirstLists ι J x n} (hEnc : g.Encoded a)
    {H : Slot → ℚ} {P : ι → ℚ} (hHyp : (g.layout w).model.Hyp H P)
    (D : Finset Slot)
    (k : Fin 3) (q : ℕ) (hq : q ≤ 28) (K : ℕ → ℕ)
    (F : Uniform2752InteriorBandFirstTerms.Front) (c e : ℕ)
    (z1 : ℕ) (hz1 : z1 < 7)
    (hSupp : Supported hEnc.catalog.menu q)
    (hNear : ∀ S ∈ a.sets, nearCol S = z1)
    (hLive : ∀ S ∈ a.sets, ∀ arc ∈ S, 7 - k.val ≤ g.first.val + 1 + arc.1.val)
    (hG : ∀ S ∈ a.sets, a.G S = gaps S)
    (hK : ∀ S ∈ a.sets, a.k S =
      ((small q (F.rate c e) S.card (Small.FirstLists.required K q S : ℤ)
        (missing S).card).map Prod.fst).getD 0)
    (hDen : ∀ S ∈ a.sets, a.denom S =
      Small.denominator (Small.FirstLists.required K q S) (a.k S))
    (hRoom : ∀ S ∈ a.sets, Small.FirstLists.required K q S ≤ 8 * (q - S.card)) :
    (g.frame w).Payment (g.layout w) D false
      (((upperRef q (F.rate c e) (6 - k.val - g.first.val) false K).getD z1 0 : ℚ) / (SCALE : ℚ))
      (BandOrder.firstPrice F.early F.late c e) := by
  have sp : (0 : ℚ) < SCALE := by exact_mod_cast scale_pos
  set first := 6 - k.val - g.first.val with hfirst
  set Rt := F.rate c e with hRt
  refine hEnc.catalog.grid_bill w hHyp D _ _ q q ?_ hSupp
    (classPrices q Rt first (capsOf q K) z1) ?_ ?_
  · intro S hS
    have hc : hEnc.catalog.menu.count S ≤ (a.fixed S).card :=
      card_le_card (@sdiff_subset ι (fun u v => Classical.propDecidable (u = v)) _ _)
    refine hc.trans ?_
    have e1 : (a.fixed S).card = S.card := by
      rw [← card_image_of_injOn (a.inj S), a.image S hS]
    exact e1.le.trans (hSupp.size S hS)
  · intro i _ p hp z hz
    obtain ⟨hS, hDel⟩ := Menu.valid _ hp
    have hS' : p.1 ∈ a.sets := hS
    have hV := hSupp.valid p.1 hS
    obtain ⟨f0le, hcol⟩ := firstClass_col_mem (k := k.val) (j := g.first.val) (hLive p.1 hS')
    have room := hRoom p.1 hS'
    obtain ⟨t, ht, -, h8, hlive, -, -, -⟩ := small_spec q Rt p.1.card
      (Small.FirstLists.required K q p.1 : ℤ) (missing p.1).card (hSupp.size p.1 hS)
      (by simpa using room)
    have hkt : a.k p.1 = t.1 := by rw [hK p.1 hS', ht]; rfl
    rw [Int.toNat_natCast] at h8
    have pay := hrefPrices_pay (hEnc.batch p.1) (q := q) (R := Rt) (i := i) K hDel hV
      (hSupp.size p.1 hS) (hSupp.skip p.1 hS) (a.image p.1 hS') (hG p.1 hS') room (hK p.1 hS')
      (by
        show a.denom p.1 = _
        rw [hDen p.1 hS', den_cast (by rw [hkt]; exact h8)]
        rfl)
      (by
        intro h0
        show a.k p.1 = 0
        have g0 : (missing p.1).card = 0 := by
          have : (hEnc.batch p.1).G = gaps p.1 := hG p.1 hS'
          rw [this, gaps_card] at h0
          omega
        rw [hkt]
        refine hlive (fun _ => ?_) g0
        rw [required_zero K hq hV g0]
        rfl)
      (le_of_eq (Uniform2752InteriorBandRates.firstRate F c e)) hz
    refine pay.trans ?_
    rw [classPrices_rate, hcol, hNear p.1 hS']
    have hf0 : (Profile.early p.1).val ∈ (range 3).filter (fun f => min first 2 ≤ f) :=
      mem_filter.mpr ⟨mem_range.mpr (Profile.early p.1).isLt, f0le⟩
    refine single_le_sum (f := fun f => (hrefPrices q Rt (capsOf q K) (7 * f + z1)
      (min 7 (i + z)) i).rate (restOf p) (code p).1) (fun f _ => ?_) hf0
    exact Prices.nn _ hSupp (mem_image_of_mem _ hp) _
  · intro j hj
    rw [sum_congr rfl fun i _ => classPrices_bill q Rt first (capsOf q K) z1 j i, sum_comm]
    calc _ ≤ ∑ f ∈ (range 3).filter (fun f => min first 2 ≤ f),
          (HRef q Rt (capsOf q K) j (7 * f + z1) : ℚ) / SCALE :=
          sum_le_sum fun f _ => hrefPrices_bill_le q Rt (capsOf q K) (7 * f + z1) j hq
      _ = ((∑ f ∈ (range 3).filter (fun f => min first 2 ≤ f),
          HRef q Rt (capsOf q K) j (7 * f + z1) : ℕ) : ℚ) / SCALE := by
          rw [Nat.cast_sum, sum_div]
      _ ≤ _ := by
          gcongr
          exact_mod_cast class_le_upper q Rt first z1 j K hz1 hj

end

#print axioms firstClass_col_mem
#print axioms required_zero
#print axioms firstNontriple
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
