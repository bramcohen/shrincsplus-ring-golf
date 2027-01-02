import Uniform2754ChainRadiusProofJointOwnerLedger
import Uniform2754ChainWarmProofTraceFinal
import Uniform2754ChainRadiusProofJointShiftLite
import Uniform2754ChainRadiusProofJointShiftDeck
import Uniform2754ChainWarmProofTraceRootFast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000

open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.GridInvoice
open Bands.Cohorts.ChainRim.Adjusted.Tight.Forward.RoundedRates (Books Correct)
open PhysicalSum.ChainRim.Temperature (Current)

theorem combinedBooks (now : Current) {D : Forward.RoundedRates.Books} (ok : Forward.RoundedRates.Correct D)
    {K : WidthPolicy} {Y : Values} (good : GridInvoice.Accepted D K Y)
    {B : TariffBook} (paid : TariffBookPaid gridUnit B) :
    (∑ i : Fin 26,retainedAt i) ≤ GridInvoice.charge D K Y +
      (∑ i, componentCost B i) + 123/1000 := by
  rw [←componentSum]
  exact GridInvoice.invoice now (familyChecked _ _ paid) ok good

theorem combinedDelta (now : Current) {D : Forward.RoundedRates.Books} (ok : Forward.RoundedRates.Correct D)
    {K : WidthPolicy} {Y : Values} (good : GridInvoice.Accepted D K Y)
    {B : TariffBook} (paid : TariffBookPaid gridUnit B)
    {q : Fin 28 → ℚ} (h : ∀ i, GridInvoice.line D K Y i + componentCost B i ≤ q i) :
    (∑ i : Fin 26,retainedAt i) ≤ 37500834 / 10^9 + (∑ i, q i) + 123/1000 := by
  refine (combinedBooks now ok good paid).trans ?_
  unfold GridInvoice.charge
  rw [add_assoc (37500834 / (10:ℚ)^9),←sum_add_distrib]
  exact add_le_add (add_le_add le_rfl (sum_le_sum fun i _ => h i)) le_rfl
#print axioms combinedDelta
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000


/-- Rounded comparison values in billionths. Cost comparisons are separate premises. -/
def surveyReference (i : Fin 28) : ℚ :=
  (([0, 0, 5, 763, 19844, 232208, 1668988, 8457475, 32800262, 100876836, 261907498, 599522178, 1179993904, 2120126021, 3287601868, 4575089205, 5847996127, 7259493009, 8435563589, 9511616259, 10439136468, 10622753497, 9710868515, 9427415206, 8954633011, 6904731505, 7868366926, 5872590058] : List ℕ)[i.val]! : ℚ)/10^9

theorem surveySum : (∑ i, surveyReference i) = 113023461225 / 10^9 := by
  norm_num [Fin.sum_univ_succ,surveyReference]

theorem surveyTotal {B : TariffBook} (paid : TariffBookPaid gridUnit B)
    (δ : Fin 28 → ℚ) (verified : ∀ i, componentCost B i ≤ surveyReference i + δ i)
    (residual : (∑ i, δ i) ≤ 4555444775 / 10^9)
    {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26, retainedAt i) ≤ directPrice unit (fun _ q d => directWord q d)
      + target + 123/1000 := by
  refine (bookRetain B paid hu).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  refine (sum_le_sum (s:=univ) (fun i _ => verified i)).trans ?_
  rw [sum_add_distrib,surveySum]
  exact (add_le_add le_rfl residual).trans (by norm_num [target])

theorem surveyFinal (δ : Fin 28 → ℚ)
    (verified : ∀ i, componentCost (oneBook gridUnit) i ≤ surveyReference i + δ i)
    (residual : (∑ i, δ i) ≤ 4555444775 / 10^9)
    {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26, retainedAt i) ≤ directPrice unit (fun _ q d => directWord q d)
      + target + 123/1000 :=
  surveyTotal (onePaid (by decide)) δ verified residual hu

open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)

theorem surveyCombined (now : Current) {D : Forward.RoundedRates.Books}
    (ok : Forward.RoundedRates.Correct D) {K : GridInvoice.WidthPolicy}
    {Y : GridInvoice.Values} (good : GridInvoice.Accepted D K Y)
    {B : TariffBook} (paid : TariffBookPaid gridUnit B)
    (δ : Fin 28 → ℚ)
    (verified : ∀ i, componentCost B i ≤ surveyReference i + δ i) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D K Y +
      (113023461225 / 10^9 + ∑ i, δ i) + 123/1000 := by
  refine (combinedBooks now ok good paid).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  rw [← surveySum,←sum_add_distrib]
  exact sum_le_sum fun i _ => verified i

#print axioms surveyCombined
#print axioms surveySum
#print axioms surveyFinal
end

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
local notation "Term" => Fin 11 → Marked → ℚ

def singleCost (u q : ℕ) (A : PairCharges) (E : Term) : ℕ → Marked → ℚ
  | 0, s => E 7 s
  | p+1, s =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => singleCost u q A E p (s.step j n t c z)) + E b s

def selectTerm (j : Band) (E : Term) : Term :=
  fun b => if dueAt b = j then E b else fun _ => 0

theorem onlyOne (J : Finset Band) (E : Term) (nn : ∀ b s,0 ≤ E b s) (b : Fin 11) (s : Marked) :
    (∑ j ∈ J, selectTerm j E b s) ≤ E b s := by
  simp only [selectTerm,ite_apply,sum_ite_eq]
  split
  · exact le_rfl
  exact nn _ _

theorem singleUpper {u q : ℕ} {A : PairCharges} {D : EndCharges} (h : Accounts u q A D)
    (E : Term) (nn : ∀ b s,0 ≤ E b s)
    (J : Finset Band) (p : ℕ) {s : Marked} (hs : Sound s q) :
    (∑ i ∈ J,lossRoll u 26 q (selectTerm i E) p s) ≤ singleCost u q A E p s := by
  have sn (i : Band) (b : Fin 11) (x : Marked) : 0 ≤ selectTerm i E b x := by
    unfold selectTerm
    split
    · exact nn _ _
    exact le_rfl
  induction p generalizing s with
  | zero =>
    simp only [lossRoll,singleCost,max_eq_right (sn _ _ _)]
    exact onlyOne J E nn 7 s
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    let F : Band → Trace := fun i j n t c z => lossRoll u 26 q (selectTerm i E)
        p (s.step j n t c z)
    have hp (i : Band) := add_nonneg (pairPositive u 26 q b ∅ s (F i)) (sn i b s)
    change (∑ i ∈ J, max 0 (taggedEstimate u 26 q b ∅ s (F i) + selectTerm i E b s)) ≤ _
    simp only [max_eq_right (hp _),sum_add_distrib]
    rw [singleCost]
    refine add_le_add ?_ (onlyOne J E nn b s)
    refine pairMany J F _ _ hs ?_ (h.stop _ _ _) ?_
    · exact fun n t c r _ j hj z => h.safe b (by unfold b; simp; omega) ∅ _ _ _ r.1 r.fit.2.1 j hj z
    intro n t c r _ j hj z hz
    exact ⟨fun i _ => lossNN ..,fun e => ih (hs.advance r hj hz e)⟩

#print axioms singleUpper
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
local notation "Term" => Fin 11 → Marked → ℚ


abbrev Walker := (Marked → ℚ) → ℚ
def Adds (W : Walker) := ∀ f g : Marked → ℚ, W (fun s => f s + g s) = W f + W g
def beginWalk (u q : ℕ) : Walker :=
  fun f => rootMix u q (fun j => f ⟨⟨j,0,0,0⟩,0,0,0⟩)
theorem beginAdds (u q : ℕ) : Adds (beginWalk u q) := by
  intro f g
  simp only [beginWalk,rootMix,mul_add,sum_add_distrib,add_div]

def passOn (u q : ℕ) (A : PairCharges) (p : ℕ) (W : Walker) : Walker :=
  let b : Fin 11 := ⟨7-(p+1),by omega⟩
  fun f => W fun s => pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => f (s.step j n t c z))

theorem stepAdd (u q : ℕ) (A : PairCharges) (b : Fin 11) (f g : Marked → ℚ) (s : Marked) :
    pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => f (s.step j n t c z) + g (s.step j n t c z)) =
    pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => f (s.step j n t c z)) +
    pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => g (s.step j n t c z)) := by
  simp only [pairedStep,planned,dualScan,scan]
  iterate 5
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [←mul_add]
    congr 1
  split
  · rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    ring
  simp

theorem passAdds (u q : ℕ) (A : PairCharges) (p : ℕ) {W : Walker} (h : Adds W) :
    Adds (passOn u q A p W) := by
  intro f g
  simp only [passOn,stepAdd]
  exact h _ _

def collect (u q : ℕ) (A : PairCharges) (E : Term) : ℕ → Walker → ℚ
  | 0, W => W (E 7)
  | p+1, W => collect u q A E p (passOn u q A p W) +
      W (E ⟨7-(p+1),by omega⟩)

theorem collectEq (u q : ℕ) (A : PairCharges) (E : Term) (p : ℕ) {W : Walker} (h : Adds W) :
    collect u q A E p W = W (singleCost u q A E p) := by
  induction p generalizing W with
  | zero => rfl
  | succ p ih =>
    rw [collect,ih (passAdds u q A p h)]
    simp only [passOn]
    rw [← h]
    rfl
#print axioms collectEq
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000

def singleRate (unit : ℕ) (E : LossDeck) : Rates := fun i t =>
  if t.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap i *
    rootMix (Event.width i) (t.val+1)
      (fun j => singleCost (Event.width i) (t.val+1)
        (lanes shelf unit (Event.width i)) (E i (t.val+1) d) 7 ⟨⟨j,0,0,0⟩,0,0,0⟩)

theorem singleRateBound {unit : ℕ} (hu : 0 < unit)
    (E : LossDeck) (nn : ∀ i n d b s,0 ≤ E i n d b s) :
    dutyPrice E ≤ tableCost (singleRate unit E) * 10^6 := by
  unfold dutyPrice
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  have e : (∑ j ∈ secondaryBands,tableCost (lossRate (restricted j E))) =
      tableCost (fun i t => ∑ j ∈ secondaryBands,lossRate (restricted j E) i t) := by
    unfold tableCost
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t _ => (mul_sum ..).symm
  rw [e]
  apply tableMono
  intro i t
  unfold singleRate lossRate
  by_cases low : t.val+1 ≤ 2
  · simp [low]
  simp only [if_neg low]
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos i)
  refine rootMany secondaryBands _ _ (fun j => lossInitial _ _ _ (restricted j E i (t.val+1) d)) _
    (fun j hj => ?_)
  have ready := ledger allRanks HistU16B8N1.checked hu (Event.width i) (t.val+1) (by omega)
  exact singleUpper ready (E i (t.val+1) d) (nn _ _ _) secondaryBands 7
    (s:=⟨⟨j,0,0,0⟩,0,0,0⟩) (by simp [Sound,Counts.size,hj])

#print axioms singleRateBound
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)

def forwardRate (unit : ℕ) (E : LossDeck) : Rates := fun i t =>
  if t.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap i *
    collect (Event.width i) (t.val+1) (lanes shelf unit (Event.width i)) (E i (t.val+1) d) 7
      (beginWalk (Event.width i) (t.val+1))

theorem forwardEq (unit : ℕ) (E : LossDeck) :
    forwardRate unit E = singleRate unit E := by
  funext i t
  simp only [forwardRate,singleRate,collectEq _ _ _ _ _ (beginAdds _ _),beginWalk]

def measured (i : Fin 28) :=
  (∑ j, Load.commonPrice j i * forwardRate (2^500) (naturalDeck gridUnit) j i) * 10^6

theorem measuredBound : dutyPrice (naturalDeck gridUnit) ≤ ∑ i,measured i := by
  refine (singleRateBound (unit:=2^500) (by positivity) _ ?_).trans_eq ?_
  · intro i n d b s
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold measured tableCost
  rw [forwardEq,←sum_mul,sum_comm]

theorem warmTotal (now : Current) {D : Forward.RoundedRates.Books}
    (ok : Forward.RoundedRates.Correct D) {K : GridInvoice.WidthPolicy}
    {Y : GridInvoice.Values} (good : GridInvoice.Accepted D K Y) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D K Y + (∑ i, measured i) + 123/1000 :=
  (GridInvoice.invoice now (naturalChecked (R:=gridUnit) (by decide)) ok good).trans
    (add_le_add (add_le_add le_rfl measuredBound) le_rfl)

theorem checkedDelta (now : Current) {D : Forward.RoundedRates.Books}
    (ok : Forward.RoundedRates.Correct D) {K : GridInvoice.WidthPolicy}
    {Y : GridInvoice.Values} (good : GridInvoice.Accepted D K Y) (δ : Fin 28 → ℚ)
    (verified : ∀ i, measured i ≤ surveyReference i + δ i) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D K Y +
      (113023461225 / 10^9 + ∑ i, δ i) + 123/1000 := by
  refine (warmTotal now ok good).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  rw [←surveySum,←sum_add_distrib]
  exact sum_le_sum fun i _ => verified i
#print axioms warmTotal
#print axioms checkedDelta
end

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ

def wildDue (q : ℕ) (A : PairCharges) (G : MaxEvt) : ℕ → ℕ → ℚ
  | 0, l => G 7 l
  | p+1, l => fallback q 26 l (majorant A p l) (wildDue q A G p) + G (index p) l

variable {q u : ℕ} {A : PairCharges} {D : EndCharges} {E : Evt} {G : MaxEvt}

theorem wildPos (gp : ∀ b l,0 ≤ G b l) (p l : ℕ) : 0 ≤ wildDue q A G p l := by
  induction p generalizing l with
  | zero => exact gp _ _
  | succ p ih =>
    rw [wildDue]
    apply add_nonneg _ (gp _ _)
    unfold fallback banded lift scan
    iterate 2
      apply sum_nonneg
      intro i _
      apply mul_nonneg (by unfold Cohorts.unit; positivity)
    dsimp only
    split
    · exact sum_nonneg fun j _ => mul_nonneg (peakNN ..) (ih j)
    exact le_rfl

theorem wildBound (hu : Width u) (h : Accounts u q A D) (gp : ∀ b l,0 ≤ G b l)
    (upper : ∀ b s,Sound s q → E b s ≤ G b s.base.lit)
    (p : ℕ) (s : Marked) (hs : Sound s q) :
    singleCost u q A E p s ≤ wildDue q A G p s.base.lit := by
  induction p generalizing s with
  | zero => exact upper _ _ hs
  | succ p ih =>
    rw [singleCost,wildDue]
    refine add_le_add ?_ (upper _ _ hs)
    exact fallbackBound (w:=index p) hu hs h (by unfold index; simp; omega)
      (wildPos gp p) ih (fun _ _ => peakNN ..)
      (fun n t ht _ _ j _ => peakUpper (fun a => A (index p) ∅ s.base.lit n a j false +
        A (index p) ∅ s.base.lit n a j true) ht)

theorem finePos (h : Accounts u q A D) (ep : ∀ b s,0 ≤ E b s)
    (p : ℕ) (s : Marked) (hs : Sound s q) :
    0 ≤ singleCost u q A E p s := by
  induction p generalizing s with
  | zero => exact ep _ _
  | succ p ih =>
    rw [singleCost]
    apply add_nonneg _ (ep _ _)
    have hb : (index p).val < 8 := by unfold index; simp; omega
    have e : (0 : ℚ) = ∑ i ∈ (∅ : Finset ℕ),taggedEstimate u 26 q (index p) ∅ s
        (fun _ _ _ _ _ => (0:ℚ)) := by rw [sum_empty]
    refine e.le.trans (ChainRim.pairMany (∅ : Finset ℕ) (fun _ _ _ _ _ _ => 0) _ _
      hs ?_ (h.stop _ _ _) ?_)
    · exact fun n t c r _ j hj z => h.safe (index p) hb ∅ _ _ _ r.1 r.fit.2.1 j hj z
    intro n t c r _ j hj z hz
    refine ⟨by simp,fun guard => ?_⟩
    rw [sum_empty]
    exact ih _ (hs.advance r hj hz guard)
#print axioms wildBound
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
