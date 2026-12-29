import Uniform2754IncompleteD1CellCheck
import Uniform2754IncompleteD1BillPrice

/-! A cell check over literal moment majorants `Mhat` in place of the exact
`moments`. The bill at the exact moments picks, for each count, the cheapest
catalog item at those moments (`chooseCount`); here the check names one
catalog item per length and count instead, and every price is read at `Mhat`.
Premiums and catalog costs are monotone in the moments and the marker and area
dot products do not depend on them, so a check at `Mhat ≥ moments` covers the
cell (`CellCheckHat.cover`), given words that bound the marker and area dot
product (`CellCheckHat.Sound`). The check itself names no `hasPrices` proof.

Import closure: like `Uniform2754IncompleteD1CellCheck`, this module reaches the
excluded `Uniform2754OutsideTripleEdgeTable` (through `Uniform2754IncompleteRowsSound`),
so it does not build from a clean clone; it also needs the generated
`Uniform2754IncompleteD1Catalog`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1
open _root_.Uniform2754.D1 (Item)
set_option exponentiation.threshold 4096

/-! ### Monotonicity in the moments -/

theorem costMono {M N : ℕ → ℚ≥0} (le : ∀ d, M d ≤ N d) (q c : ℕ) (a : Item) :
    cost M q c a ≤ cost N q c a := by
  unfold cost
  gcongr
  exact premiumMono (M := M) (N := N) (q := q) (fun d _ => le d) _ c

/-! ### Bookless copies of the moment-free parts of a scheduled bill -/

def noItem : Item := ⟨0,0,0,0,0,0,0,none⟩

/-- Catalog item number `n`. -/
def pickAt (n : ℕ) : Item := _root_.Uniform2754.D1.prices.getD n noItem

/-- Route choice, with the `allowed` test decided by its own instance. -/
def routeOf (t b : ℕ) :
    {r : _root_.Uniform2754.IncompleteRows.Route // _root_.Uniform2754.IncompleteRows.Route.allowed t r} :=
  if h : (b ∈ [28,32,36,40,44] ∧ t+11 ≤ b ∧ t+22 ≤ b+8 ∧ (b = 40 → t ≤ 23)) then
    ⟨.cut b,h⟩
  else ⟨.path,True.intro⟩

theorem routeOf_eq (t b : ℕ) : routeOf t b = routeAt t b := by
  unfold routeOf routeAt
  by_cases h : (b ∈ [28,32,36,40,44] ∧ t+11 ≤ b ∧ t+22 ≤ b+8 ∧ (b = 40 → t ≤ 23))
  · rw [dif_pos h, dif_pos (show _root_.Uniform2754.IncompleteRows.Route.allowed t (.cut b) from h)]
  · rw [dif_neg h, dif_neg (show ¬_root_.Uniform2754.IncompleteRows.Route.allowed t (.cut b) from h)]

def dotOf (q t : ℕ) (v : Term t) : ℚ≥0 :=
  ∑ r ∈ range (q+1), rate firstWindows Terminal.grid Terminal.repairPrice q t r v.route * v.marks r

def markerOf (a : Schedule) (q t L c : ℕ) : ℚ≥0 :=
  ((List.ofFn fun i : Fin (Secondary.height t L) =>
    exactLevel q L c (i.val+1) (routeOf t (a.path L c (i.val+1)))).map (dotOf q t)).sum

def priceOf (a : Schedule) (L : ℕ) : ℚ≥0 := (max 1 (a.price L):ℕ) / (1000:ℚ≥0)
def xOf (a : Schedule) (L r : ℕ) : ℚ := if 0 < a.x L r then a.x L r else 1

def areaTermOf (a : Schedule) (q t m L : ℕ) : Term t :=
  let v := unitTilt q t (Secondary.height t L) L (a.base L)
  ⟨(routeOf t (a.areaPath L)).val,(routeOf t (a.areaPath L)).property,
    fun r => nonnegPart
      (Layout.areaScale (L:=L) v Terminal.grid r (priceOf a L) (xOf a L r) *
        Layout.unitTotal m q L (priceOf a L)
          (Layout.spotBonus (L:=L) exactFollow v Terminal.grid r (priceOf a L) (xOf a L r)) /
        xOf a L r ^ r)⟩

variable (a : Schedule) (book : hasPrices) (M : ℕ → ℚ≥0) {q t m : ℕ} (hi : q ≤ 28)

theorem marker_eq (L c : ℕ) : (a.bill book M q t m hi).marker M L c = markerOf a q t L c := by
  unfold Bill.marker markerOf
  simp only [routeOf_eq]
  rfl

theorem areaDot_eq (L : ℕ) :
    ((a.bill book M q t m hi).plan.row M).dot q ((a.bill book M q t m hi).plan.areaTerm L) =
      dotOf q t (areaTermOf a q t m L) := by
  unfold areaTermOf
  simp only [routeOf_eq]
  rfl

/-- The selected counts requiring a catalog price. For c ≤ L the selected charge
is already zero by `Schedule.missing`, including forest lengths seven and eight. -/
def Live (a : Schedule) (q m L c : ℕ) : Prop :=
  a.explicit q m L = true ∧ ¬ Layout.Backward.maxTravel m q L < 2048-L ∧ 2 ≤ c ∧ c ≤ q ∧ L < c

instance (a : Schedule) (q m L c : ℕ) : Decidable (Live a q m L c) := by
  unfold Live; exact inferInstance

/-- The named catalog price for count `c` at length `L`, read at `N`. -/
def chosenPrice (a : Schedule) (pick : ℕ → ℕ → ℕ) (N : ℕ → ℚ≥0) (q m L c : ℕ) : ℚ≥0 :=
  if Live a q m L c then cost N q c (pickAt (pick L c)) else 0

theorem priceAt_le {L c : ℕ} {b : Item} (mem : b ∈ _root_.Uniform2754.D1.prices)
    (fit : applies m L (Secondary.height t L) c b) :
    (a.bill book M q t m hi).priceAt M L c ≤ cost M q c b := by
  unfold Bill.priceAt
  split
  · rename_i h
    have live : useForest a.forest q L = true := by
      have e : a.explicit q m L = true := h.1
      simp only [Schedule.explicit,Bool.or_eq_true,decide_eq_true_eq] at e
      exact e.resolve_right (fun w => h.2.1 w.2)
    exact (chooseCount book M m t live hi h.2.2.2).choose_spec.2 b mem fit
  · exact zero_le

instance (m L h c : ℕ) (b : Item) : Decidable (applies m L h c b) := by
  unfold applies; exact inferInstance

/-- Applicability of the named items, over the only lengths and counts that can be live. -/
def Fits (a : Schedule) (pick : ℕ → ℕ → ℕ) (q t m : ℕ) : Prop :=
  ∀ L < 9, ∀ c < q+1, Live a q m L c →
    pick L c < _root_.Uniform2754.D1.prices.length ∧
      applies m L (Secondary.height t L) c (pickAt (pick L c))

instance (a : Schedule) (pick : ℕ → ℕ → ℕ) (q t m : ℕ) : Decidable (Fits a pick q t m) := by
  unfold Fits; exact inferInstance

theorem liveShort {L c : ℕ} (h : Live a q m L c) : L < 9 ∧ c < q+1 := by
  have e : a.explicit q m L = true := h.1
  simp only [Schedule.explicit,useForest,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at e
  have l8 : L ≤ 8 := by rcases e with ⟨_,_,h8,_⟩|⟨h8,_⟩ <;> exact h8
  exact ⟨by omega, Nat.lt_succ_of_le h.2.2.2.1⟩

/-- Every scheduled cell has a simultaneous choice for all required forest counts.
This only proves applicability, independently of the cost and the marker bounds. -/
theorem fitsWitness (s : Schedule) (q t m : ℕ) (hq : q ≤ 28) :
    ∃ pick, Fits s pick q t m := by
  have one (L c : ℕ) : ∃ i : ℕ, Live s q m L c →
      i < _root_.Uniform2754.D1.prices.length ∧
        applies m L (Secondary.height t L) c (pickAt i) := by
    by_cases live : Live s q m L c
    · obtain ⟨sel,travel,_,le,more⟩ := live
      simp only [Schedule.explicit,Bool.or_eq_true,decide_eq_true_eq] at sel
      have forest := sel.resolve_right (fun z => travel z.2)
      simp only [useForest,Bool.and_eq_true,decide_eq_true_eq] at forest
      have lo : 1 ≤ L := forest.2.1
      have six : L ≤ 6 := forest.2.2.2.resolve_right (by omega)
      obtain ⟨b,mem,ok⟩ := available lo six (min_le_right (35-t) _) (le.trans hq) m
      obtain ⟨i,lt,eq⟩ := List.getElem_of_mem mem
      refine ⟨i,fun _ => ⟨lt,?_⟩⟩
      unfold pickAt
      rw [List.getD_eq_getElem _ _ lt,eq]
      exact ok
    · exact ⟨0,fun h => (live h).elim⟩
  exact ⟨fun L c => (one L c).choose,fun L _ c _ => (one L c).choose_spec⟩

theorem priceAt_chosen {N : ℕ → ℚ≥0} (le : ∀ d, M d ≤ N d) {pick : ℕ → ℕ → ℕ}
    (fits : Fits a pick q t m) (L c : ℕ) :
    (a.bill book M q t m hi).priceAt M L c ≤ chosenPrice a pick N q m L c := by
  unfold chosenPrice
  split
  · rename_i h
    obtain ⟨lt, fit⟩ := fits L (liveShort a h).1 c (liveShort a h).2 h
    have mem : pickAt (pick L c) ∈ _root_.Uniform2754.D1.prices := by
      unfold pickAt
      rw [List.getD_eq_getElem _ _ lt]
      exact List.getElem_mem lt
    exact (priceAt_le a book M hi mem fit).trans (costMono le q c _)
  · rename_i h
    by_cases few : c ≤ L
    · exact le_of_eq (a.missing book hi M t m L c (.inr (.inr (.inr few))))
    unfold Bill.priceAt
    split
    · rename_i selected
      exact (h ⟨selected.1, selected.2.1, selected.2.2.1, selected.2.2.2,
        Nat.lt_of_not_ge few⟩).elim
    · exact le_rfl

/-! ### The primed bill totals

The marker and the area dot product do not depend on the moments but are
too costly for the kernel (one `rate` on a path route already exceeds 10 GB
over the import), so the totals read them from words `mk` and `ad`, and the
words' soundness (`MarkerWords`, `AreaWords`) is a separate input. -/

def pieceHat (a : Schedule) (pick : ℕ → ℕ → ℕ) (N : ℕ → ℚ≥0) (mk : ℕ → ℕ → ℚ≥0)
    (q m L c : ℕ) : ℚ≥0 :=
  if a.explicit q m L then chosenPrice a pick N q m L c * mk L c else 0

def areaHat (a : Schedule) (N : ℕ → ℚ≥0) (ad : ℕ → ℚ≥0) (q m L : ℕ) : ℚ≥0 :=
  if a.explicit q m L then 0 else premium N q 0 (priceOf a L) * ad L

def byCountHat (a : Schedule) (pick : ℕ → ℕ → ℕ) (N : ℕ → ℚ≥0) (mk : ℕ → ℕ → ℚ≥0)
    (q t m c : ℕ) : ℚ≥0 :=
  ∑ s ∈ range (gapLimit q (t+11)), pieceHat a pick N mk q m (s+1) c

def areaTotalHat (a : Schedule) (N : ℕ → ℚ≥0) (ad : ℕ → ℚ≥0) (q t m : ℕ) : ℚ≥0 :=
  ∑ s ∈ range (gapLimit q (t+11)), areaHat a N ad q m (s+1)

/-- Marker words bound the marker wherever a count is priced. -/
def MarkerWords (a : Schedule) (mk : ℕ → ℕ → ℚ≥0) (q t m : ℕ) : Prop :=
  ∀ L c, Live a q m L c → markerOf a q t L c ≤ mk L c

/-- Area words bound the area dot product at every summed length on the area route. -/
def AreaWords (a : Schedule) (ad : ℕ → ℚ≥0) (q t m : ℕ) : Prop :=
  ∀ s < gapLimit q (t+11), a.explicit q m (s+1) = false →
    dotOf q t (areaTermOf a q t m (s+1)) ≤ ad (s+1)

theorem byCount_le {N : ℕ → ℚ≥0} (le : ∀ d, M d ≤ N d) {pick : ℕ → ℕ → ℕ}
    (fits : Fits a pick q t m) {mk : ℕ → ℕ → ℚ≥0} (marks : MarkerWords a mk q t m) (c : ℕ) :
    (a.bill book M q t m hi).byCount M c ≤ byCountHat a pick N mk q t m c := by
  unfold Bill.byCount byCountHat
  refine sum_le_sum fun s _ => ?_
  unfold Bill.piece pieceHat
  change (if a.explicit q m (s+1) = true then _ else _) ≤ _
  by_cases e : a.explicit q m (s+1) = true
  · simp only [e, if_true]
    rw [marker_eq]
    have pc := priceAt_chosen a book M hi le fits (s+1) c
    by_cases lv : Live a q m (s+1) c
    · exact mul_le_mul pc (marks _ _ lv) zero_le zero_le
    · have z : (a.bill book M q t m hi).priceAt M (s+1) c = 0 := by
        refine le_antisymm (pc.trans ?_) zero_le
        unfold chosenPrice
        rw [if_neg lv]
      rw [z, zero_mul]
      exact zero_le
  · simp only [e, if_false, Bool.false_eq_true, le_refl]

theorem areaTotal_le {N : ℕ → ℚ≥0} (le : ∀ d, M d ≤ N d) {ad : ℕ → ℚ≥0}
    (dots : AreaWords a ad q t m) :
    (a.bill book M q t m hi).areaTotal M ≤ areaTotalHat a N ad q t m := by
  unfold Bill.areaTotal areaTotalHat
  refine sum_le_sum fun s hs => ?_
  unfold Bill.area areaHat
  change (if a.explicit q m (s+1) = true then _ else _) ≤ _
  by_cases e : a.explicit q m (s+1) = true
  · simp only [e, if_true, le_refl]
  · simp only [e, if_false, Bool.false_eq_true]
    unfold Bill.atLength
    rw [if_neg (show ¬ (a.bill book M q t m hi).explicitForest (s+1) = true from e), areaDot_eq]
    exact mul_le_mul (premiumMono (M := M) (N := N) (q := q) (fun d _ => le d) _ 0)
      (dots s (mem_range.mp hs) (by simpa using e)) zero_le zero_le

/-- `Bill.fits` with the primed totals at `N ≥ M`. -/
theorem fitsHat (lo : 1 ≤ q) {N : ℕ → ℚ≥0} (le : ∀ d, M d ≤ N d) {pick : ℕ → ℕ → ℕ}
    (fits : Fits a pick q t m) {mk : ℕ → ℕ → ℚ≥0} (marks : MarkerWords a mk q t m)
    {ad : ℕ → ℚ≥0} (dots : AreaWords a ad q t m) (W : ℚ≥0) {x r b target : ℕ}
    (forest : _root_.Uniform2754.D1.Packed.Inputs N (W * 2^192) q
      (fun c => byCountHat a pick N mk q t m c * 2^252) (q-1) x r)
    (tail : areaTotalHat a N ad q t m * W * 2^444 ≤ b)
    (budget : (_root_.Uniform2754.D1.Packed.loop (q-1) x r _root_.Uniform2754.D1.Packed.zero + b) *
      10^8 ≤ target * 2^444) :
    (∑ s ∈ range (gapLimit q (t+11)), (a.bill book M q t m hi).atLength M (s+1)) * W ≤
      (target:ℚ≥0)/10^8 := by
  set p := a.bill book M q t m hi
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ≥0) < 2^444)
  rw [mul_right_comm]
  have scaled : (∑ s ∈ range (gapLimit q (t+11)), p.atLength M (s+1)) * W * 2^444 ≤
      ((_root_.Uniform2754.D1.Packed.loop (q-1) x r _root_.Uniform2754.D1.Packed.zero + b : ℕ):ℚ≥0) := by
    rcases eq_or_lt_of_le (show (0:ℚ≥0) ≤ W from zero_le) with h | h
    · simp only [←h,mul_zero,zero_mul]
      exact zero_le
    have ok := _root_.Uniform2754.D1.Packed.checked lo forest (mul_pos h (by positivity))
    rw [Bill.splitTotal p M lo,Nat.cast_add]
    have cnt : (∑ j ∈ range (q-1), p.byCount M (j+2)) ≤
        ∑ j ∈ range (q-1), byCountHat a pick N mk q t m (j+2) :=
      sum_le_sum fun j _ => byCount_le a book M hi le fits marks _
    have ar := areaTotal_le a book M hi (q := q) (t := t) (m := m) le dots
    calc ((∑ j ∈ range (q-1), p.byCount M (j+2)) + p.areaTotal M) * W * 2^444
        ≤ ((∑ j ∈ range (q-1), byCountHat a pick N mk q t m (j+2)) + areaTotalHat a N ad q t m) *
            W * 2^444 := by gcongr
      _ = (∑ j ∈ range (q-1), byCountHat a pick N mk q t m (j+2) * 2^252) * (W * 2^192) +
            areaTotalHat a N ad q t m * W * 2^444 := by
          rw [←sum_mul]; ring
      _ ≤ _ := add_le_add ok tail
  refine (mul_le_mul_of_nonneg_right scaled zero_le).trans ?_
  exact_mod_cast budget

/-! ### The cell check -/

/-- A cell check at literal moment majorants. Every field is closed (no
`hasPrices` proof, no exact moments) and all but the two word functions are
decidable; `Sound` is the separate claim that the words bound the
moment-free marker and area dot product. -/
structure CellCheckHat (Mhat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0)
    (i : Fin 28) (j : Fin 44) (k : Fin 3) where
  schedule : Schedule
  pick : ℕ → ℕ → ℕ
  marker : ℕ → ℕ → ℚ≥0
  areaDot : ℕ → ℚ≥0
  momentsWord : ℕ
  termsWord : ℕ
  areaWord : ℕ
  fit : Fits schedule pick (i.val+1) (j.val+1) (Layout.minAge k (j.val+1))
  forest : _root_.Uniform2754.D1.Packed.Inputs (Mhat j k i) (multiplier i k * 2^192) (i.val+1)
    (fun c => byCountHat schedule pick (Mhat j k i) marker (i.val+1) (j.val+1)
      (Layout.minAge k (j.val+1)) c * 2^252)
    i.val momentsWord termsWord
  area : areaTotalHat schedule (Mhat j k i) areaDot (i.val+1) (j.val+1) (Layout.minAge k (j.val+1)) *
    multiplier i k * 2^444 ≤ areaWord
  fits : (_root_.Uniform2754.D1.Packed.loop i.val momentsWord termsWord _root_.Uniform2754.D1.Packed.zero + areaWord) *
    10^8 ≤ _root_.Uniform2754.D1.cells i j k * 2^444

def CellCheckHat.Sound {Mhat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0} {i : Fin 28} {j : Fin 44}
    {k : Fin 3} (x : CellCheckHat Mhat i j k) : Prop :=
  MarkerWords x.schedule x.marker (i.val+1) (j.val+1) (Layout.minAge k (j.val+1)) ∧
    AreaWords x.schedule x.areaDot (i.val+1) (j.val+1) (Layout.minAge k (j.val+1))

private theorem unscaleHat (i : Fin 28) (k : Fin 3) (z : ℚ≥0) (n : ℕ)
    (le : z * multiplier i k ≤ (n:ℚ≥0)/10^8) :
    Load.commonPrice k i * (Load.unitCap k * ((2*z:ℚ≥0):ℚ)) * 10^6 ≤ (n:ℚ)/10^8 := by
  have b := NNRat.coe_le_coe.mpr le
  push_cast at b ⊢
  refine le_trans (le_of_eq ?_) b
  change _ = (z:ℚ) * (Load.commonPrice k i * (Load.unitCap k * 2) * 10^6)
  ring

/-- The monotonicity lemma: a check at majorants of the exact moments, with
sound words, covers the cell. -/
theorem CellCheckHat.cover {Mhat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0}
    (dom : ∀ j k i d, moments j k i d ≤ Mhat j k i d)
    (book : hasPrices) {i : Fin 28} {j : Fin 44} {k : Fin 3}
    (x : CellCheckHat Mhat i j k) (sound : x.Sound) : Covered book i j k := by
  refine ⟨x.schedule,?_⟩
  have bound := fitsHat x.schedule book (moments j k i) i.isLt (Nat.succ_pos _)
    (dom j k i) x.fit sound.1 sound.2 (multiplier i k) x.forest x.area x.fits
  exact unscaleHat i k _ _ bound

theorem checkedInvoiceHat {Mhat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0}
    (dom : ∀ j k i d, moments j k i d ≤ Mhat j k i d) (book : hasPrices)
    (input : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      (i,j,k) ∉ emptyCases → ∃ x : CellCheckHat Mhat i j k, x.Sound) :
    totalCost gapRows ≤ 50813 / 100 := by
  apply invoice book
  intro i j k active lo
  by_cases h : (i,j,k) ∈ emptyCases
  · exact emptyCovered book (casesChecked (i,j,k) h)
  obtain ⟨x, sound⟩ := input i j k active lo h
  exact x.cover dom book sound

/-- With no forest selected no count is priced, so marker words are vacuous. -/
theorem markerWords_noForest {a : Schedule} (nf : ∀ L, a.forest L = false)
    (mk : ℕ → ℕ → ℚ≥0) (q t m : ℕ) : MarkerWords a mk q t m := by
  intro L c h
  exfalso
  have e : a.explicit q m L = true := h.1
  simp only [Schedule.explicit,useForest,nf,Bool.false_and,Bool.false_or,
    decide_eq_true_eq] at e
  exact h.2.1 e.2

#print axioms fitsWitness
#print axioms priceAt_chosen
#print axioms CellCheckHat.cover
#print axioms checkedInvoiceHat
#print axioms markerWords_noForest
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
