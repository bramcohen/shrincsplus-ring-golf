import Uniform2754ChainRadiusProofJointShiftLightSixRun
import Uniform2754ChainRadiusProofJointShiftLightSixSum
import Uniform2754ChainRadiusProofJointShiftLightFourPaid
import Uniform2754ChainRadiusProofJointShiftLightSumMask
import Uniform2754ChainRadiusProofJointShiftLightSumStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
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
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)

open WideFinal
namespace Six

def countStage (u q : ℕ) (b : Fin 11) (V : Marked → ℕ) (W : Counter) :=
  ∑ y ∈ (allMarked q).image young,
    sumTo (lineCost u b q (Paired.Duty.start y) false false (incoming q u b 14 y (V y))
      (W (7-(b.val+1)))) (q+1)

def countRoot (u q l : ℕ) (W : Counter) :=
  let w := Paired.Duty.start (origin l)
  sumTo (lineCost u 0 q w false false (incomingWord u 0 q w) (W 6)) (q+1)

def price (q e t : ℕ) (i : Fin 3) (W : Counter) (P : Marked → ℕ) (p : ℕ) :=
  let u := Event.width i
  if p=7 then
    let z := sumTo (fun l => Nat.choose q l * ((u-1)^(q-l) * countRoot u q l W)) (q+1)
    (z:ℚ)/(((u^q * deckUnit gridUnit i q 0):ℕ):ℚ)
  else if p=0 then
    let z := ∑ s ∈ allMarked q, prescribed grid u q e t 6 s * P s
    (z:ℚ)/((2^192 * deckUnit gridUnit i q 7:ℕ):ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let v := prescribed grid u q e t (b.val-1)
    let z := countStage u q b (encodeYoung q v) W
    (z:ℚ)/((2^192 * deckUnit gridUnit i q b:ℕ):ℚ)


def scaled (t : Fin 28) (e a : ℕ) (i : Fin 3) (W : Counter) (P : Marked → ℕ) (p : ℕ) :=
  Load.commonPrice i t * (Load.unitCap i * price (t.val+1) e a i W P p) * 10^6

structure TaggedOK (q : ℕ) (i : Fin 3) (W : Counter) (P : Marked → ℕ) : Prop where
  low : 3 ≤ q
  high : q ≤ 28
  seed : ∀ d h w, tagged q w → merged (actualCharge q) i d h false w ≤ W 0 h w.k
  now : ∀ d s, s ∈ allMarked q →
    merged (actualCharge q) i d false true (Paired.Duty.start s) ≤ P s
  step : ∀ m < 6, TaggedCount (Event.width i) (6-m) q (W m) (W (m+1))

namespace TaggedOK
variable {q : ℕ} {i : Fin 3} {W : Counter} {P : Marked → ℕ}

theorem table (ok : TaggedOK q i W P) (d : Fin 4) :
    TableOK 5 (Event.width i) q (fun a _ w => merged (actualCharge q) i d a false w) (convert W) := by
  refine ⟨ok.seed d, ?_⟩
  intro m hm a w hw
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide
  unfold tableStep convert
  rw [show 7-(m+1)=6-m by omega]
  exact taggedCountLe28 _ _ _ _ _ _ _ hu (by omega) ok.low ok.high hw (ok.step m hm)

theorem root (ok : TaggedOK q i W P) (d : Fin 4) (l : ℕ) (hl : l<q+1) :
    pricedRoot (merged (actualCharge q)) i q d l ≤ countRoot (Event.width i) q l W := by
  refine (viaRootLe (ok.table d) l hl).trans ?_
  unfold viaRoot countRoot
  dsimp only
  rw [sumTo_eq]
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide
  have hw : valid (Paired.Duty.start (origin l)) q := by
    simp [valid,Paired.Duty.start,origin]
    omega
  exact sum_le_sum fun n _ => lineCostLe28 _ _ _ _ _ _ _ _ _ (by decide) ok.high
    (small _ _ _ _ ok.high hu hw)

theorem stage (ok : TaggedOK q i W P) (d : Fin 4) (b : Fin 11) (hb : b.val ≤ 7)
    (V : Marked → ℕ) :
    pricedStage (merged (actualCharge q)) i q d b V ≤ countStage (Event.width i) q b V W := by
  refine (viaTableLe (ok.table d) b V).trans ?_
  unfold viaTable countStage
  dsimp only
  simp only [sumTo_eq]
  exact sum_le_sum fun y hy => sum_le_sum fun n _ =>
    lineCostLe28 _ _ _ _ _ _ _ _ _ hb ok.high (incomingSmall _ _ _ _ _ ok.high hy)


theorem ticketLe (ok : TaggedOK q i W P) (e a p : ℕ) :
    (∑ d,finalTicket grid gridUnit i q e a d p) ≤ price q e a i W P p := by
  have h : Billed (actualCharge q) q := fun _ _ _ _ _ => le_rfl
  refine (sum_le_sum fun d _ => pricedTicketLe h grid i e a d p).trans ?_
  rw [←mergedTicket]
  unfold pricedTicket price
  dsimp only
  split
  · rw [sumTo_eq]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    refine sum_le_sum fun l hl => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    exact ok.root 0 l (mem_range.mp hl)
  split
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact sum_le_sum fun s hs => Nat.mul_le_mul_left _ (ok.now 0 s hs)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ok.stage 0 _ (by dsimp;omega) _))
    (Nat.cast_nonneg _)

#print axioms ticketLe
def collectRow (q : ℕ) (Z : SmallLane.Panel) (off : Bool) (w : Window) (x : ℕ) :=
  let e := x%(q+1)
  let l := x/(q+1)
  if w.k+e+l+2 ≤ q ∧ w.k+w.x+e+l ≤ q then
    rowWeight q 16 w x * SmallLane.collect Z w.k e l off
  else 0

def rowCharge (q : ℕ) (Z : SmallLane.Panel) (off : Bool) (w : Window) :=
  sumTo (collectRow q Z off w) ((q+1)^2)

def ReadyEnd (q : ℕ) (Z : SmallLane.Panel) (V : CountFee) :=
  ∀ off w, tagged q w → rowCharge q Z off w ≤ V off w.k

theorem collectMerged {q : ℕ} {Z : SmallLane.Panel} (ok : SmallLane.Prices q Z)
    (i : Fin 3) (d : Fin 4) (h j : Bool) (w : Window) (x : ℕ) :
    rowWeight q (Event.width i) w x * (∑ t,contracted 5 gridUnit i q t h j w (x%(q+1)) (x/(q+1)))
      ≤ collectRow q Z (h || j) w x := by
  unfold collectRow
  dsimp only
  by_cases hw : w.k+w.x+x%(q+1)+x/(q+1) ≤ q
  · refine (Nat.mul_le_mul_left _ (SmallLane.combined ok i h j w _ _ hw)).trans ?_
    split
    · next hc =>
      rw [if_pos ⟨hc,hw⟩]
      exact le_rfl
    rw [mul_zero];exact Nat.zero_le _
  have z : rowWeight q (Event.width i) w x=0 := if_neg hw
  rw [z,zero_mul]
  exact Nat.zero_le _

/-- The counter comparison only needs the entry estimate on the rows
    charged to a tagged window. The small-panel proof below supplies this
    estimate for its own range, independently of the counter's load bound. -/
theorem readyInvoiceBy {q : ℕ} (fee : Bool → Window → ℕ → ℕ) {V : CountFee}
    (lo : 3≤q) (hi : q≤28) (cert : ∀ off w, tagged q w → sumTo (fee off w) ((q+1)^2) ≤ V off w.k)
    (i : Fin 3) (W : Counter) (eq : W 0 = V)
    (row : ∀ (h j : Bool) (w : Window), tagged q w → ∀ x < (q+1)^2,
      rowWeight q (Event.width i) w x * (∑ t,contracted 5 gridUnit i q t h j w (x%(q+1)) (x/(q+1)))
        ≤ fee (h || j) w x)
    (steps : ∀ m < 6, TaggedCount (Event.width i) (6-m) q (W m) (W (m+1))) :
    TaggedOK q i W (firstPrice V) := by
  have bound (d : Fin 4) (h j : Bool) (w : Window) (hw : tagged q w) :
      merged (actualCharge q) i d h j w ≤ V (h || j) w.k := by
    refine le_trans ?_ (cert (h || j) w hw)
    unfold merged actualCharge fast
    rw [sumTo_eq,sum_comm]
    refine sum_le_sum fun x hx => ?_
    rw [←mul_sum]
    exact row h j w hw x (mem_range.mp hx)
  refine ⟨lo,hi,?_,?_,steps⟩
  · intro d h w hw
    rw [eq]
    simpa only [Bool.or_false] using bound d h false w hw
  intro d s hs
  apply bound d false true
  have a := (memUniverse s q).mp hs
  simp [tagged,valid,Paired.Duty.start,Sound,Counts.size] at a ⊢
  omega

theorem readyInvoice28 {q : ℕ} {Z : SmallLane.Panel} {V : CountFee}
    (lo : 3≤q) (hi : q≤28) (cert : ReadyEnd q Z V)
    (i : Fin 3) (W : Counter) (eq : W 0 = V)
    (row : ∀ (h j : Bool) (w : Window), tagged q w → ∀ x < (q+1)^2,
      rowWeight q (Event.width i) w x * (∑ t,contracted 5 gridUnit i q t h j w (x%(q+1)) (x/(q+1)))
        ≤ collectRow q Z (h || j) w x)
    (steps : ∀ m < 6, TaggedCount (Event.width i) (6-m) q (W m) (W (m+1))) :
    TaggedOK q i W (firstPrice V) :=
  readyInvoiceBy (collectRow q Z) lo hi cert i W eq row steps

/-- A one-slot invoice keeps D = 1 in the last positive-budget row.
    The two-slot invoice below is still available for smaller loads. -/
def collectRowFrom (slots : ℕ) (i : Fin 3) (q : ℕ) (Z : SmallLane.Panel) (off : Bool) (w : Window) (x : ℕ) :=
  let e := x%(q+1)
  let l := x/(q+1)
  if w.k+e+l+slots ≤ q ∧ w.k+w.x+e+l ≤ q then
    rowWeight q (Event.width i) w x * SmallLane.collectAt i Z w.k e l off
  else 0

def ReadyEndFrom (slots : ℕ) (i : Fin 3) (q : ℕ) (Z : SmallLane.Panel) (V : CountFee) :=
  ∀ off w, tagged q w → sumTo (collectRowFrom slots i q Z off w) ((q+1)^2) ≤ V off w.k

theorem collectMergedWithin {slots q S : ℕ} {Z : SmallLane.Panel} (ok : SmallLane.RowsWithin slots q S Z)
    (i : Fin 3) (h j : Bool) (w : Window) (x : ℕ)
    (inside : min q (w.k+w.x+w.y+w.z+x%(q+1)+x/(q+1)) ≤ S) :
    rowWeight q (Event.width i) w x * (∑ t,contracted 5 gridUnit i q t h j w (x%(q+1)) (x/(q+1)))
      ≤ collectRowFrom slots i q Z (h || j) w x := by
  unfold collectRowFrom
  dsimp only
  by_cases hw : w.k+w.x+x%(q+1)+x/(q+1) ≤ q
  · refine (Nat.mul_le_mul_left _ (SmallLane.combinedWithin ok i h j w _ _ hw inside)).trans ?_
    split
    · next hc =>
      rw [if_pos ⟨hc,hw⟩]
      exact le_rfl
    rw [mul_zero];exact Nat.zero_le _
  have z : rowWeight q (Event.width i) w x=0 := if_neg hw
  rw [z,zero_mul]
  exact Nat.zero_le _

theorem collectMergedFrom {slots q : ℕ} {Z : SmallLane.Panel} (ok : SmallLane.RowPricesAt slots q Z)
    (i : Fin 3) (h j : Bool) (w : Window) (x : ℕ) :
    rowWeight q (Event.width i) w x * (∑ t,contracted 5 gridUnit i q t h j w (x%(q+1)) (x/(q+1)))
      ≤ collectRowFrom slots i q Z (h || j) w x :=
  collectMergedWithin ok.withinTop i h j w x (min_le_left _ _)

/-- The panel reads the occupied bound after this row's arrivals. -/
def entryRowS (slots : ℕ) (i : Fin 3) (q S : ℕ) (Z : ℕ → SmallLane.Panel)
    (off : Bool) (w : Window) (x : ℕ) :=
  collectRowFrom slots i q (Z (min q (S+x%(q+1)+x/(q+1)))) off w x

def ReadyEndS (slots : ℕ) (i : Fin 3) (q : ℕ) (Z : ℕ → SmallLane.Panel)
    (V : Bool → ℕ → ℕ → ℕ) :=
  ∀ off w, tagged q w →
    sumTo (entryRowS slots i q (w.k+w.x+w.y+w.z) Z off w) ((q+1)^2) ≤
      V off w.k (w.k+w.x+w.y+w.z)

theorem merged_le_seedS {slots q : ℕ} {Z : ℕ → SmallLane.Panel} {V : Bool → ℕ → ℕ → ℕ}
    (i : Fin 3) (prices : ∀ S ≤ q, SmallLane.RowsWithin slots q S (Z S))
    (cert : ReadyEndS slots i q Z V) (d : Fin 4) (h j : Bool) (w : Window) (hw : tagged q w) :
    merged (actualCharge q) i d h j w ≤ V (h || j) w.k (w.k+w.x+w.y+w.z) := by
  refine le_trans ?_ (cert (h || j) w hw)
  unfold merged actualCharge fast
  rw [sumTo_eq,sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [←mul_sum]
  let S := min q (w.k+w.x+w.y+w.z+x%(q+1)+x/(q+1))
  exact collectMergedWithin (prices S (min_le_left _ _)) i h j w x le_rfl

theorem ReadyEndFrom.constant {slots q : ℕ} {i : Fin 3} {Z : SmallLane.Panel} {V : CountFee}
    (cert : ReadyEndFrom slots i q Z V) :
    ReadyEndS slots i q (fun _ => Z) (fun h k _ => V h k) :=
  fun off w hw => cert off w hw

#print axioms merged_le_seedS

theorem readyInvoiceFrom {slots q : ℕ} {Z : SmallLane.Panel} {V : CountFee}
    (ok : SmallLane.RowPricesAt slots q Z) (lo : 3≤q) (hi : q≤28)
    (i : Fin 3) (cert : ReadyEndFrom slots i q Z V) (W : Counter) (eq : W 0 = V)
    (steps : ∀ m < 6, TaggedCount (Event.width i) (6-m) q (W m) (W (m+1))) :
    TaggedOK q i W (firstPrice V) :=
  readyInvoiceBy (collectRowFrom slots i q Z) lo hi cert i W eq
    (fun h j w _ x _ => collectMergedFrom ok i h j w x) steps

#print axioms readyInvoiceFrom

/-- The wide panel charges a full coefficient per mask above five lanes.
    Its certificate therefore uses its own row totals. -/
def collectRowAt (i : Fin 3) (q : ℕ) (Z : SmallLane.Panel) (off : Bool) (w : Window) (x : ℕ) :=
  let e := x%(q+1)
  let l := x/(q+1)
  if w.k+e+l+2 ≤ q ∧ w.k+w.x+e+l ≤ q then
    rowWeight q (Event.width i) w x * SmallLane.collectAt i Z w.k e l off
  else 0

def ReadyEndAt (i : Fin 3) (q : ℕ) (Z : SmallLane.Panel) (V : CountFee) :=
  ∀ off w, tagged q w → sumTo (collectRowAt i q Z off w) ((q+1)^2) ≤ V off w.k

theorem collectMergedAt {q : ℕ} {Z : SmallLane.Panel} (ok : SmallLane.RowPrices q Z)
    (i : Fin 3) (h j : Bool) (w : Window) (x : ℕ) :
    rowWeight q (Event.width i) w x * (∑ t,contracted 5 gridUnit i q t h j w (x%(q+1)) (x/(q+1)))
      ≤ collectRowAt i q Z (h || j) w x := by
  unfold collectRowAt
  dsimp only
  by_cases hw : w.k+w.x+x%(q+1)+x/(q+1) ≤ q
  · refine (Nat.mul_le_mul_left _ (SmallLane.combinedAt ok i h j w _ _ hw)).trans ?_
    split
    · next hc =>
      rw [if_pos ⟨hc,hw⟩]
      exact le_rfl
    rw [mul_zero];exact Nat.zero_le _
  have z : rowWeight q (Event.width i) w x=0 := if_neg hw
  rw [z,zero_mul]
  exact Nat.zero_le _

theorem readyInvoiceAt {q : ℕ} {Z : SmallLane.Panel} {V : CountFee}
    (ok : SmallLane.RowPrices q Z) (lo : 3≤q) (hi : q≤28)
    (i : Fin 3) (cert : ReadyEndAt i q Z V) (W : Counter) (eq : W 0 = V)
    (steps : ∀ m < 6, TaggedCount (Event.width i) (6-m) q (W m) (W (m+1))) :
    TaggedOK q i W (firstPrice V) :=
  readyInvoiceBy (collectRowAt i q Z) lo hi cert i W eq
    (fun h j w _ x _ => collectMergedAt ok i h j w x) steps

#print axioms readyInvoiceAt

theorem readyInvoice {q : ℕ} {Z : SmallLane.Panel} {V : CountFee} (ok : SmallLane.Prices q Z)
    (lo : 3≤q) (hi : q≤6) (cert : ReadyEnd q Z V)
    (i : Fin 3) (W : Counter) (eq : W 0 = V)
    (steps : ∀ m < 6, TaggedCount (Event.width i) (6-m) q (W m) (W (m+1))) :
    TaggedOK q i W (firstPrice V) :=
  readyInvoice28 lo (by omega) cert i W eq
    (fun h j w _ x _ => collectMerged ok i 0 h j w x) steps

#print axioms readyInvoice28
#print axioms readyInvoice

structure WidthBound (t : Fin 28) (H : Thresholds) (i : Fin 3) (W : Counter) (P : Marked → ℕ)
    (v : Fin 8 → ℕ) : Prop where
  valid : TaggedOK (t.val+1) i W P
  bound : ∀ p : Fin 8, scaled t (H i t).1 (H i t).2 i W P p.val ≤ (v p:ℚ)/10^9

theorem bill (t : Fin 28) (H : Thresholds)
    (W : Fin 3 → Counter) (P : Fin 3 → Marked → ℕ) (v : Fin 3 → Fin 8 → ℕ)
    (ok : ∀ i, WidthBound t H i (W i) (P i) (v i)) :
    (∑ p ∈ range 8, subtotal grid H t p) ≤ ∑ i, ∑ p, ((v i p:ℚ)/10^9) := by
  have ht := (ok 0).valid.low
  conv_rhs => rw [sum_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun p _ => ?_
  unfold subtotal
  rw [if_neg (by omega),sum_mul]

  refine sum_le_sum fun i _ => ?_
  rw [←mul_sum]
  have bv := (ok i).bound p
  have step := (ok i).valid.ticketLe (H i t).1 (H i t).2 p.val
  refine le_trans (b:=Load.commonPrice i t * (Load.unitCap i *
    price (t.val+1) (H i t).1 (H i t).2 i (W i) (P i) p.val) * 10^6) ?_ ?_
  · apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
    exact mul_le_mul_of_nonneg_left step (Load.capPos i)
  exact bv

#print axioms bill
end TaggedOK
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


