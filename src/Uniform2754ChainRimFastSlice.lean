import Uniform2754ChainRimBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Polynomial _root_.Uniform2754.ChainRimPack

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

structure MenuItem where
  visit : ℕ
  lo : ℕ
  hi : ℕ
  wStay : ℕ
  wFollow : ℕ

def forceItem {β : Type} (m : MenuItem) (k : MenuItem → β) : β :=
  canon m.visit fun visit =>
  canon m.lo fun lo =>
  canon m.hi fun hi =>
  canon m.wStay fun wStay =>
  canon m.wFollow fun wFollow =>
    k ⟨visit, lo, hi, wStay, wFollow⟩

theorem forceItem_eq {β : Type} (m : MenuItem) (k : MenuItem → β) :
    forceItem m k = k m := by
  rcases m with ⟨visit, lo, hi, wStay, wFollow⟩
  simp only [forceItem, canon_eq]

def forceMenu {β : Type} : List MenuItem → (List MenuItem → β) → β
  | [], k => k []
  | a :: as, k =>
    forceItem a fun a' =>
      forceMenu as fun as' =>
        k (a' :: as')

theorem forceMenu_eq {β : Type} :
    ∀ (l : List MenuItem) (k : List MenuItem → β), forceMenu l k = k l
  | [], _ => rfl
  | a :: as, k => by
    simp only [forceMenu, forceItem_eq, forceMenu_eq as]

def cntPk (pk x y z w : ℕ) : ℕ :=
  if x * y * z * w = 0 then 0 else
    (((pk >>> (6936 * ((z - 1) + 17 * (w - 1)))) % (2 ^ 6936)) >>>
      (24 * ((x - 1) + 17 * (y - 1)))) % _root_.Alias29.CDF.R

theorem cntPk_eq (b x y z w : ℕ) : cntPk (Paths.packed b) x y z w = Paths.cnt b x y z w := rfl

def itemCount (pk b : ℕ) (t : Fin 4 → ℕ) (m : MenuItem) : ℕ :=
  if readily b t m.visit then
    cntPk pk (selected b t m.lo m.hi 0) (selected b t m.lo m.hi 1)
      (selected b t m.lo m.hi 2) (selected b t m.lo m.hi 3)
  else 0

def menuItemOf (v : Status) (A D : Prop) [Decidable A] [Decidable D] (n : ℕ) (r : Run) :
    MenuItem :=
  let a := r.atom 1
  let w := quickRate v A D n r
  ⟨a.visit, a.lo, a.hi, if still v r then 0 else w, if still v r then w else 0⟩

def menuItems (v : Status) (u : ℕ) (A D : Prop) [Decidable A] [Decidable D] (n b : ℕ) :
    List MenuItem :=
  (Paired.menu v u b).dedup.map (menuItemOf v A D n)

def evalMenu (pk b : ℕ) (t : Fin 4 → ℕ) : List MenuItem → Linear
  | [] => ⟨0, 0⟩
  | m :: ms =>
    let rest := evalMenu pk b t ms
    if m.wStay == 0 && m.wFollow == 0 then
      rest
    else
      let c := itemCount pk b t m
      ⟨m.wStay * c + rest.stay, m.wFollow * c + rest.follow⟩

theorem evalMenu_map (v : Status) (A D : Prop) [Decidable A] [Decidable D]
    (n b : ℕ) (t : Fin 4 → ℕ) :
    ∀ (L : List Run),
      evalMenu (Paths.packed b) b t (L.map (menuItemOf v A D n)) =
        ⟨(L.map fun r => if still v r then 0 else quickRate v A D n r * quickCount b t r).sum,
          (L.map fun r => if still v r then quickRate v A D n r * quickCount b t r else 0).sum⟩
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons, evalMenu, evalMenu_map v A D n b t rs]
    by_cases hw : ((menuItemOf v A D n r).wStay == 0 && (menuItemOf v A D n r).wFollow == 0) = true
    · rw [if_pos hw]
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      have h0 : quickRate v A D n r = 0 := by
        rcases hw with ⟨h1, h2⟩
        unfold menuItemOf at h1 h2
        cases hstill : still v r <;> simp [hstill] at h1 h2 <;> assumption
      simp [h0]
    · rw [if_neg hw]
      have hc : itemCount (Paths.packed b) b t (menuItemOf v A D n r) = quickCount b t r := by
        by_cases hr : readily b t (r.atom 1).visit <;>
          simp [itemCount, quickCount, spanCount, cntPk_eq, menuItemOf, hr]
      rw [hc]
      unfold menuItemOf
      cases still v r <;> simp

def fastProfileWith (pk b : ℕ) (mL mM mR : List MenuItem) (t : Fin 4 → ℕ) : LineTriple :=
  canon (t 0) fun x =>
  canon (t 1) fun y =>
  canon (t 2) fun z =>
  canon (t 3) fun w =>
    let q := refour x y z w
    ⟨evalMenu pk b q mL, evalMenu pk b q mM, evalMenu pk b q mR⟩

theorem fastProfileWith_eq (u b n : ℕ) (t : Fin 4 → ℕ) :
    fastProfileWith (Paths.packed b) b
      (menuItems .centered u False False n b)
      (menuItems .pending u True False n b)
      (menuItems .pending u True True n b) t = materialize u b n t := by
  simp only [fastProfileWith, materialize, canon_eq, refour_eq, quickProfile,
    menuItems, evalMenu_map, quickLine]

def fastRankWith (pk : ℕ) (b : Fin 11) (mL mM mR : List MenuItem) (x : Masks.Mask)
    (bins rows size i : ℕ) : Bool :=
  if h : i < radix b.val then
    let t := testRank b.val ⟨i, h⟩ x
    let j := extractBin bins i
    decide (j < size) &&
      matchRow (fastProfileWith pk b.val mL mM mR t) (asLines rows j)
  else true

theorem fastRankWith_eq (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (bins rows size : ℕ) :
    fastRankWith (Paths.packed b.val) b
      (menuItems .centered u False False n b.val)
      (menuItems .pending u True False n b.val)
      (menuItems .pending u True True n b.val) x bins rows size =
    fastRank u b n x bins rows size := by
  funext i
  simp only [fastRankWith, fastRank, fastProfileWith_eq]

def fastSlice (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (bins rows size a len : ℕ) : Bool :=
  canon (Paths.packed b.val) fun pk =>
  canon bins fun bins' =>
  canon rows fun rows' =>
  forceMenu (menuItems .centered u False False n b.val) fun mL =>
  forceMenu (menuItems .pending u True False n b.val) fun mM =>
  forceMenu (menuItems .pending u True True n b.val) fun mR =>
    slice (fastRankWith pk b mL mM mR x bins' rows' size) a len

theorem fastSlice_eq (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (bins rows size a len : ℕ) :
    fastSlice u b n x bins rows size a len =
      slice (fastRank u b n x bins rows size) a len := by
  simp only [fastSlice, canon_eq, forceMenu_eq, fastRankWith_eq]

theorem fastSliceValid {u : ℕ} {b : Fin 11} {n : ℕ} {x : Masks.Mask}
    {bins rows size a len : ℕ}
    (h : fastSlice u b n x bins rows size a len = true) :
    Valid (fastRank u b n x bins rows size) a (a + len) := by
  rw [fastSlice_eq] at h
  exact sliceValid h

theorem slice_of_valid {f : ℕ → Bool} {a : ℕ} :
    ∀ {len : ℕ}, Valid f a (a + len) → slice f a len = true
  | 0, _ => rfl
  | len + 1, h => by
    rw [slice, Bool.and_eq_true]
    exact ⟨slice_of_valid (fun i hi hl => h i hi (by omega)),
      h (a + len) (by omega) (by omega)⟩

theorem slice_sub {f : ℕ → Bool} {m : ℕ} (h : Valid f 0 m) (a len : ℕ) (hle : a + len ≤ m) :
    slice f a len = true :=
  slice_of_valid (fun i _ hl => h i (Nat.zero_le i) (Nat.lt_of_lt_of_le hl hle))

#print axioms fastSliceValid
#print axioms slice_sub

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
