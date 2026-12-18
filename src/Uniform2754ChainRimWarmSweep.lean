import Uniform2754ChainRimOffsetAction
import Uniform2754ChainRimInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack












open _root_.Short2755.Primary.RootGame.Alias29.Geometry


structure Ready (W : RowPlan) (u k q : ℕ) (A : PairCharges) (D : EndCharges)
    (d : Fin 4) (T : Offset.WordPrice) : Prop where
  wildNN : ∀ p ≤ 7,∀ j,0 ≤ W.wild p j
  majorNN : ∀ p < 7,∀ l ≤ q,∀ n j,0 ≤ W.major p l n j
  safe : ∀ p < 7,∀ l ≤ q,∀ n t,t ≤ n → l+n ≤ q → n < k → ∀ j ≤ l+n,
    A (index p) ∅ l n t j false + A (index p) ∅ l n t j true ≤ W.major p l n j
  baseAll : ∀ s,Sound s q → pooled u k q d A D s T ≤ W.wild 0 s.base.lit
  baseKept : ∀ s,Sound s q → W.keep 0 s → pooled u k q d A D s T ≤ W.quoted 0 s
  rollAll : ∀ p < 7,∀ l ≤ q, fallback q k l (W.major p l) (W.wild p) ≤ W.wild (p+1) l
  rollKept : ∀ p < 7,∀ s, Sound s q → W.keep (p+1) s →
    W.step u k q A p s ≤ W.quoted (p+1) s

variable {u k q : ℕ} {A : PairCharges} {D : EndCharges} {d : Fin 4} {T : Offset.WordPrice}

theorem checked {W : RowPlan} (hu : Width u) (h : Accounts u q A D)
    (r : Ready W u k q A D d T) {p : ℕ} (hp : p ≤ 7) :
    ∀ s, Sound s q →
      sweep u k q d A D T p s ≤ W.wild p s.base.lit ∧
      sweep u k q d A D T p s ≤ W.read p s := by
  induction p with
  | zero =>
    intro s hs
    rw [sweep]
    refine ⟨r.baseAll s hs,?_⟩
    unfold RowPlan.read
    split
    · exact r.baseKept s hs ‹_›
    exact r.baseAll s hs
  | succ p ih =>
    intro s hs
    have hb : (index p).val < 8 := by unfold index; simp; omega
    have hl : s.base.lit ≤ q := by unfold Sound Counts.size at hs; omega
    have hw : sweep u k q d A D T (p+1) s ≤ W.wild (p+1) s.base.lit := by
      rw [sweep]
      refine le_trans ?_ (r.rollAll p hp _ hl)
      exact fallbackBound (w:=index p) (V:=sweep u k q d A D T p) hu hs h hb
        (r.wildNN _ (by omega)) (fun v hv => (ih (by omega) v hv).1) (r.majorNN p hp _ hl)
        (r.safe p hp _ hl)
    refine ⟨hw,?_⟩
    unfold RowPlan.read
    split
    · rename_i hk
      rw [sweep]
      refine le_trans ?_ (r.rollKept p hp s hs hk)
      exact pairedOrder (w:=index p) (F:=sweep u k q d A D T p) (G:=W.read p) h hb hs
        (fun v hv => (ih (by omega) v hv).2)
    exact hw

theorem root {W : RowPlan} (hu : Width u) (h : Accounts u q A D)
    (r : Ready W u k q A D d T) :
    rootMix u q (entry u k q d A D T) ≤ rootMix u q W.initial := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold entry RowPlan.initial
  split
  · exact le_rfl
  have hq := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact (checked hu h r le_rfl _ (by simp [Sound,Counts.size,hq])).2

def Verified (W : Plans) (A : ℕ → PairCharges) (D : EndCharges) (Y : Offset.Tables) :=
  ∀ i n,3≤n → n≤28 → ∀ d,Ready (W i n d) (Event.width i) 26 n (A (Event.width i)) D d (Y i n d)

theorem priceByPlan {W : Plans} {B : ℕ → PairCharges} {Y : Offset.Tables}
    (h : ∀ u q,q≤28 → Accounts u q (B u) D)
    (r : Verified W B D Y) :
    tableCost (accountRate B D Y) ≤ tableCost (planRate W) := by
  apply tableMono
  intro i j
  unfold accountRate planRate
  split
  · exact le_rfl
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  apply sum_le_sum
  intro d _
  exact mul_le_mul_of_nonneg_left
    (root hu (h _ _ (by omega)) (r i _ (by omega) (by omega) d)) (Load.capPos i)


open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim (guide)
def amount (Y : Band → Offset.Tables) (E : LossDeck) (j : Band) : ℚ :=
  tableCost (if j.val < 3 then Offset.directEstimate j (Y j) else lossRate (restricted j E)) * 10^6

def retainedPrice (Y : Band → Offset.Tables) (E : LossDeck) : ℚ :=
  (∑ j, amount Y E j) + 123/1000

def Direct (choose : Guide) (Y : Band → Offset.Tables) :=
  ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,Offset.GuideCheck choose i n d j (Y j i n d)

theorem retained {choose : Guide} {Y : Band → Offset.Tables} {E : LossDeck}
    (plain : Direct choose Y) (due : Due choose E) :
    (∑ i : Fin 26, retainedAt i) ≤ retainedPrice Y E := by
  have bound : tableCost actualFour ≤ retainedPrice Y E / 10^6 := by
    refine Offset.fourPrices choose Y (amount Y E) plain ?_ ?_
    · intro j hj
      rw [amount,if_pos hj,mul_div_cancel_right₀ _ (by norm_num)]
    intro j hj
    rw [amount,if_neg (not_lt.mpr hj),mul_div_cancel_right₀ _ (by norm_num)]
    exact lossBill _ hj _ (splitLoss due j)
  rw [retained_exact] at bound
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10^6)).mp bound

def directPrice (unit : ℕ) (Y : Offset.Tables) :=
  tableCost (accountRate (lanes shelf unit) (finalLane HistU16B8N1.catalogue unit) Y) * 10^6

theorem combinedPrice {unit : ℕ} (hu : 0 < unit) (Y : Offset.Tables) (E : LossDeck) :
    retainedPrice (fun _ => Y) E ≤ directPrice unit Y + dutyPrice E + 123/1000 := by
  unfold retainedPrice
  rw [←sum_filter_add_sum_filter_not _ (fun j : Band => j.val < 3)]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · refine le_trans (b := (∑ j ∈ primaryBands,tableCost (Offset.directEstimate j Y))*10^6) ?_
      (mul_le_mul_of_nonneg_right (accountBound _ _ (ledger allRanks HistU16B8N1.checked hu) _ _) (by norm_num))
    rw [sum_mul]
    exact sum_le_sum fun j hj => by rw [amount,if_pos (mem_filter.mp hj).2]
  unfold dutyPrice secondaryBands
  exact sum_le_sum fun j hj => by rw [amount,if_neg (mem_filter.mp hj).2]


def Checks (W : Plans) (unit : ℕ) (Y : Offset.Tables) :=
  Verified W (lanes shelf unit) (finalLane HistU16B8N1.catalogue unit) Y

theorem planLimit {unit : ℕ} (hu : 0 < unit) {W : Plans} {Y : Offset.Tables} (ck : Checks W unit Y) :
    directPrice unit Y ≤ tableCost (planRate W) * 10^6 :=
  mul_le_mul_of_nonneg_right (priceByPlan (ledger allRanks HistU16B8N1.checked hu) ck) (by norm_num)
