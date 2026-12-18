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
def TaggedCount (u b q : ℕ) (F G : CountFee) :=
  ∀ (k x y z : Fin (q+1)), k.val+x.val+y.val+z.val ≤ q →
    ∀ (ty tz : Fin 4) (h : Bool), (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
      countRun u b q F h ⟨k,x,y,z,0,ty,tz⟩ ≤ G h k

theorem taggedCountLe (u b q : ℕ) (F G : CountFee) (h : Bool) (w : Window)
    (hu : u≤64) (hb : b≤7) (hl : 3≤q) (hq : q≤5) (hw : tagged q w)
    (ok : TaggedCount u b q F G) :
    (∑ n ∈ range (q+1),vectorCost 5 u b q w h true (incomingWord u b q w)
      (countState F) n) ≤ G h w.k := by
  refine (runUpper _ _ _ _ _ _ hu hb hq hw.1).trans ?_
  unfold tagged valid at hw
  exact ok ⟨w.k,by omega⟩ ⟨w.x,by omega⟩ ⟨w.y,by omega⟩ ⟨w.z,by omega⟩ hw.1
    ⟨w.ty,by omega⟩ ⟨w.tz,by omega⟩ h hw.2.2.2.2.2.1 hw.2.2.2.2.2.2

structure TaggedOK (q : ℕ) (i : Fin 3) (W : Counter) (P : Marked → ℕ) : Prop where
  low : 3 ≤ q
  high : q ≤ 5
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
  exact taggedCountLe _ _ _ _ _ _ _ hu (by omega) ok.low ok.high hw (ok.step m hm)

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
  exact sum_le_sum fun n _ => lineCostLe _ _ _ _ _ _ _ _ _ (by decide) ok.high
    (small _ _ _ _ (le_trans ok.high (by decide)) hu hw)

theorem stage (ok : TaggedOK q i W P) (d : Fin 4) (b : Fin 11) (hb : b.val ≤ 7)
    (V : Marked → ℕ) :
    pricedStage (merged (actualCharge q)) i q d b V ≤ countStage (Event.width i) q b V W := by
  refine (viaTableLe (ok.table d) b V).trans ?_
  unfold viaTable countStage
  dsimp only
  simp only [sumTo_eq]
  exact sum_le_sum fun y hy => sum_le_sum fun n _ =>
    lineCostLe _ _ _ _ _ _ _ _ _ hb ok.high (incomingSmall _ _ _ _ _ (le_trans ok.high (by decide)) hy)


theorem ticketLe (ok : TaggedOK q i W P) (p : ℕ) :
    (∑ d,finalTicket grid gridUnit i q 1 1 d p) ≤ SmallOK.price q i W P p := by
  have h : Billed (actualCharge q) q := fun _ _ _ _ _ => le_rfl
  refine (sum_le_sum fun d _ => pricedTicketLe h grid i 1 1 d p).trans ?_
  rw [←mergedTicket]
  unfold pricedTicket SmallOK.price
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
theorem collectMerged {q : ℕ} {X Y : MenuRate} (ok : SmallMenus q X Y)
    (i : Fin 3) (d : Fin 4) (h j : Bool) (w : Window) (x : ℕ) :
    rowWeight q (Event.width i) w x * (∑ t,contracted 5 gridUnit i q t h j w (x%(q+1)) (x/(q+1)))
      ≤ collectRow q X Y (h || j) w x := by
  unfold collectRow
  dsimp only
  by_cases hw : w.k+w.x+x%(q+1)+x/(q+1) ≤ q
  · refine (Nat.mul_le_mul_left _ (sumCollection ok i h j w _ _ hw)).trans ?_
    split
    · next hc =>
      rw [if_pos ⟨hc,hw⟩]
      exact le_rfl
    rw [mul_zero];exact Nat.zero_le _
  have z : rowWeight q (Event.width i) w x=0 := if_neg hw
  rw [z,zero_mul]
  exact Nat.zero_le _

theorem readyInvoice {q : ℕ} {X Y : MenuRate} {V : CountFee} (ok : SmallMenus q X Y)
    (cert : ReadyEnd q X Y V)
    (i : Fin 3) (W : Counter) (eq : W 0 = V)
    (steps : ∀ m < 6, TaggedCount (Event.width i) (6-m) q (W m) (W (m+1))) :
    TaggedOK q i W (firstPrice V) := by
  have bound (d : Fin 4) (h j : Bool) (w : Window) (hw : tagged q w) :
      merged (actualCharge q) i d h j w ≤ V (h || j) w.k := by
    refine le_trans ?_ (cert (h || j) w hw)
    unfold rowCharge merged actualCharge fast
    rw [sumTo_eq,sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [←mul_sum]
    exact collectMerged ok i d h j w x
  refine ⟨ok.low,ok.high,?_,?_,steps⟩
  · intro d h w hw
    rw [eq]
    simpa only [Bool.or_false] using bound d h false w hw
  intro d s hs
  apply bound d false true
  have a := (memUniverse s q).mp hs
  simp [tagged,valid,Paired.Duty.start,Sound,Counts.size] at a ⊢
  omega

#print axioms readyInvoice

structure WidthBound (t : Fin 28) (i : Fin 3) (W : Counter) (P : Marked → ℕ)
    (v : Fin 8 → ℕ) : Prop where
  valid : TaggedOK (t.val+1) i W P
  bound : ∀ p : Fin 8, SmallOK.scaled t i W P p.val ≤ (v p:ℚ)/10^9

theorem bill (t : Fin 28) (H : Thresholds) (eq : ∀ i, H i t = (1,1))
    (W : Fin 3 → Counter) (P : Fin 3 → Marked → ℕ) (v : Fin 3 → Fin 8 → ℕ)
    (ok : ∀ i, WidthBound t i (W i) (P i) (v i)) :
    (∑ p ∈ range 8, subtotal grid H t p) ≤ ∑ i, ∑ p, ((v i p:ℚ)/(4*10^9)) := by
  have ht := (ok 0).valid.low
  conv_rhs => rw [sum_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun p _ => ?_
  unfold subtotal
  rw [if_neg (by omega),sum_mul]

  refine sum_le_sum fun i _ => ?_
  rw [eq,←mul_sum]
  have bv := (ok i).bound p
  have step := (ok i).valid.ticketLe p.val
  refine le_trans (b:=Load.commonPrice i t * (Load.unitCap i *
    SmallOK.price (t.val+1) i (W i) (P i) p.val) * 10^6) ?_ ?_
  · apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
    exact mul_le_mul_of_nonneg_left step (Load.capPos i)
  unfold SmallOK.scaled at bv
  linarith only [bv]

#print axioms bill
end TaggedOK
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


