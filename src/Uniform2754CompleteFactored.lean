import Uniform2754CompleteTransferBox
import Uniform2754CompletePenaltyClass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

abbrev Five := ℕ × ℕ × ℕ × ℕ × ℕ

def fromFive (v : Five) : Rolling.Census :=
  ⟨v.2.2.2.1,v.2.2.2.2,v.1,v.2.1,v.2.2.1⟩

def asFive (w : Rolling.Census) : Five := (w.b,w.c,w.d,w.centers,w.a)

def small (n : ℕ) := range (n+1)

def cube (n : ℕ) := small n ×ˢ small n ×ˢ small n ×ˢ small n ×ˢ small n

theorem census_cube (n : ℕ) (F : Grid) :
    (∑ w ∈ allCensus n, F w) =
    ∑ x ∈ small n, ∑ y ∈ small n, ∑ D ∈ small n, ∑ i ∈ small n, ∑ u ∈ small n,
      if i+u+x+y+D ≤ n then F ⟨i,u,x,y,D⟩ else 0 := by
  trans ∑ v ∈ (cube n).filter (fun v => (fromFive v).load ≤ n), F (fromFive v)
  · refine sum_bij' (fun w _ => asFive w) (fun v _ => fromFive v) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    · intro w hw
      have le := mem_allCensus.mp hw
      refine mem_filter.mpr ⟨?_,le⟩
      unfold Rolling.Census.load at le
      refine mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_range.mpr ?_,
        mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_range.mpr ?_,
          mem_range.mpr ?_⟩⟩⟩⟩ <;> dsimp [asFive] <;> omega
    exact fun _ h => mem_allCensus.mpr (mem_filter.mp h).2
  rw [sum_filter]
  simp only [cube,sum_product]
  iterate 5 refine sum_congr rfl fun _ _ => ?_
  dsimp [fromFive,Rolling.Census.load]
  split_ifs with h
  · exact if_pos h
  · exact if_neg h

def endCarry (d : ℕ) (w : Rolling.Census) := if d=32 then w.c else 0

def axes (d : ℕ) (w z : Rolling.Census) :=
  w.d=z.d ∧ (if d=32 then 0 else w.c)=z.c ∧ w.b+endCarry d w ≤ z.b

def lateMarks (d : ℕ) (w z : Rolling.Census) := z.b-w.b-endCarry d w

theorem changed_iff (d : ℕ) (w z : Rolling.Census) (a r : ℕ) (ha : a ≤ z.a) :
    (Rolling.changed (decide (d=32)) (unitOf (blockAt d w z a r)) (sourceOf w) w.a 0 = z)
      ↔ axes d w z := by
  rcases z with ⟨k,A,B,C,D⟩
  dsimp at ha
  by_cases h : d=32 <;>
    simp [Rolling.changed,unitOf,blockAt,inverseShape,sourceOf,axes,endCarry,h] <;> omega

theorem box_size (d : ℕ) (w z : Rolling.Census) (a r : ℕ)
    (hw : w.load ≤ n) (hz : z.load ≤ n) (ha : a ≤ z.a) (hr : r ≤ w.a) :
    CarrierFinite.fitsSize n (sourceOf w) (blockAt d w z a r) := by
  simp only [CarrierFinite.fitsSize,sourceOf,blockAt,inverseShape,Rolling.Census.load] at *
  refine ⟨?_,?_,trivial,?_⟩ <;> omega

def openAt (z : Rolling.Census) (a : ℕ) := z.centers+(z.a-a)

theorem valid_iff (d : ℕ) (w z : Rolling.Census) (a r : ℕ) :
    shapeValid (blockAt d w z a r) ↔
      w.centers ≤ openAt z a ∧ r ≤ a+lateMarks d w z := by
  simp [shapeValid,blockAt,inverseShape,sourceOf,openAt,lateMarks,endCarry]

def releaseFactor (n d i o t : ℕ) :=
  (o-i).choose t * radix (decide (d=32))^(n-t)

theorem box_advance (n d : ℕ) (w z : Rolling.Census) (a r : ℕ)
    (ha : a ≤ z.a) (hr : r ≤ w.a) :
    advanceNum n (decide (d=32)) (blockAt d w z a r) (sourceOf w) z w.a 0 =
      if axes d w z then releaseFactor n d w.centers (openAt z a) (w.a-r) else 0 := by
  have ok : Rolling.admissible (unitOf (blockAt d w z a r)) (sourceOf w) w.a 0 ↔
      w.a-r ≤ openAt z a - w.centers := by
    simp [Rolling.admissible,unitOf,blockAt,inverseShape,sourceOf,Block.departures,
      Block.opened,openAt,hr]
  simp only [advanceNum,ok,changed_iff d w z a r ha]
  by_cases h : w.a-r ≤ openAt z a - w.centers
  · unfold openAt at h
    simp only [h,true_and,releaseNum,releaseFactor,Block.departures,Block.opened,unitOf,
      blockAt,inverseShape,sourceOf,openAt,add_zero]
  · simp [h,releaseFactor,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

/-- After fixing the held labels, only the release factor and the slot
demand still depend on the number withdrawn. -/
def boxProduct (n d : ℕ) (A : RankNumbers) (B : SlotNumbers)
    (w z : Rolling.Census) (a r : ℕ) :=
  if axes d w z ∧ w.centers ≤ openAt z a ∧ r ≤ a+lateMarks d w z then
    (∑ m ∈ CarrierFinite.masks, A d z.centers (z.a-a) w.centers m *
      B d (w.a+w.c+w.d) (openAt z a) (a+lateMarks d w z) a r m) *
      releaseFactor n d w.centers (openAt z a) (w.a-r)
  else 0

theorem box_product (d : ℕ) (A : RankNumbers) (B : SlotNumbers)
    (w z : Rolling.Census) (a r : ℕ)
    (hw : w.load ≤ n) (hz : z.load ≤ n) (ha : a ≤ z.a) (hr : r ≤ w.a) :
    inBox n d (menuNumbers n A B d) w z a r = boxProduct n d A B w z a r := by
  rw [inBox,termAt,box_advance n d w z a r ha hr,menuNumbers,boxProduct]
  have h := box_size d w z a r hw hz ha hr
  by_cases hv : shapeValid (blockAt d w z a r)
  · rw [if_pos hv,if_pos ⟨h,hv⟩]
    rw [valid_iff] at hv
    by_cases e : axes d w z
    · rw [if_pos e,if_pos ⟨e,hv⟩]
      simp [rankAt,slotAt,blockAt,inverseShape,sourceOf,openAt,lateMarks,endCarry]
    rw [if_neg e,if_neg (fun x => e x.1),mul_zero]
  rw [if_neg hv,if_neg (fun x => hv ((valid_iff d w z a r).mpr x.2))]

def xTerm (n d : ℕ) (U : Grid) (o r x y D g i u : ℕ) :=
  if i+u+x+y+D ≤ n ∧ r ≤ u ∧ CompletePolicy.penalty (u+y+D)=g then
    U ⟨i,u,x,y,D⟩ * releaseFactor n d i o (u-r)
  else 0

def xRow (n d : ℕ) (U : Grid) (o r x y D g i : ℕ) :=
  ∑ u ∈ small n, xTerm n d U o r x y D g i u

def yRow (n d : ℕ) (U : Grid) (A : RankNumbers)
    (k f r x y D g : ℕ) (m : CarrierFinite.Mask) :=
  ∑ i ∈ small n, if i ≤ k+f then xRow n d U (k+f) r x y D g i * A d k f i m else 0

def xyRow (n d : ℕ) (U : Grid) (A : RankNumbers) (B : SlotNumbers)
    (z : Rolling.Census) (x y D a r : ℕ) :=
  let w : Rolling.Census := ⟨0,0,x,y,D⟩
  if axes d w z ∧ r ≤ a+lateMarks d w z then
    ∑ g ∈ range 3, ∑ m ∈ CarrierFinite.masks,
      yRow n d U A z.centers (z.a-a) r x y D g m *
        B d (demandRep g) (openAt z a) (a+lateMarks d w z) a r m
  else 0

def padded (n d : ℕ) (U : Grid) (A : RankNumbers) (B : SlotNumbers)
    (w z : Rolling.Census) (a r : ℕ) :=
  if w.load ≤ n ∧ r ≤ w.a then U w * boxProduct n d A B w z a r else 0

theorem padded_transfer (d : ℕ) (U : Grid) (A : RankNumbers) (B : SlotNumbers)
    (w z : Rolling.Census) (hz : z.load ≤ n) :
    (if w.load ≤ n then U w * transferAt n d (menuNumbers n A B d) w z else 0) =
    ∑ a ∈ range (z.a+1), ∑ r ∈ small n, padded n d U A B w z a r := by
  by_cases hw : w.load ≤ n
  · rw [if_pos hw,transfer_box,mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mul_sum]
    have le : w.a ≤ n := by unfold Rolling.Census.load at hw;omega
    trans ∑ r ∈ range (w.a+1), padded n d U A B w z a r
    · refine sum_congr rfl fun r hr => ?_
      have lt := Nat.le_of_lt_succ (mem_range.mp hr)
      rw [padded,if_pos ⟨hw,lt⟩,box_product d A B w z a r hw hz
        (Nat.le_of_lt_succ (mem_range.mp ha)) lt]
    apply sum_subset (range_mono (Nat.succ_le_succ le))
    intro r _ h
    exact if_neg fun p => h (mem_range.mpr (Nat.lt_succ_of_le p.2))
  simp [padded,hw]

theorem switch_pairs {α β γ δ : Type} (I : Finset α) (U : Finset β)
    (G : Finset γ) (M : Finset δ) (F : α → β → γ → δ → ℕ) :
    (∑ i ∈ I, ∑ u ∈ U, ∑ g ∈ G, ∑ m ∈ M, F i u g m) =
      ∑ g ∈ G, ∑ m ∈ M, ∑ i ∈ I, ∑ u ∈ U, F i u g m := by
  trans ∑ p ∈ I ×ˢ U, ∑ t ∈ G ×ˢ M, F p.1 p.2 t.1 t.2
  · simp only [sum_product]
  rw [sum_comm]
  simp only [sum_product]

def xyTerm (n d : ℕ) (U : Grid) (A : RankNumbers) (B : SlotNumbers)
    (z : Rolling.Census) (x y D a r i u g : ℕ) (m : CarrierFinite.Mask) :=
  let w : Rolling.Census := ⟨0,0,x,y,D⟩
  if i ≤ openAt z a then
    xTerm n d U (openAt z a) r x y D g i u * A d z.centers (z.a-a) i m *
      B d (demandRep g) (openAt z a) (a+lateMarks d w z) a r m
  else 0

theorem padded_split {B : SlotNumbers} (hb : ByPenalty B)
    (n d : ℕ) (U : Grid) (A : RankNumbers) (z : Rolling.Census) (x y D a r i u : ℕ)
    (ok : axes d ⟨0,0,x,y,D⟩ z ∧ r ≤ a+lateMarks d ⟨0,0,x,y,D⟩ z) :
    padded n d U A B ⟨i,u,x,y,D⟩ z a r =
      ∑ g ∈ range 3, ∑ m ∈ CarrierFinite.masks, xyTerm n d U A B z x y D a r i u g m := by
  have ax : axes d ⟨i,u,x,y,D⟩ z := ok.1
  have lm : lateMarks d ⟨i,u,x,y,D⟩ z = lateMarks d ⟨0,0,x,y,D⟩ z := rfl
  by_cases h : i ≤ openAt z a
  case neg => simp [padded,boxProduct,xyTerm,h]
  by_cases p : i+u+x+y+D ≤ n ∧ r ≤ u
  case neg =>
    have bad (g : ℕ) : ¬ (i+u+x+y+D ≤ n ∧ r ≤ u ∧ CompletePolicy.penalty (u+y+D)=g) :=
      fun e => p ⟨e.1,e.2.1⟩
    simp [padded,Rolling.Census.load,xyTerm,xTerm,p,bad]
  rw [sum_eq_single_of_mem _ (penalty_mem (u+y+D))]
  · simp only [padded,Rolling.Census.load,p.1,p.2,true_and,boxProduct,ax,h,lm,ok.2,
      xyTerm,xTerm,↓reduceIte,sum_mul,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← hb d (u+y+D)]
    ring
  intro g _ ne
  simp [xyTerm,xTerm,Ne.symm ne]

theorem padded_xy {B : SlotNumbers} (hb : ByPenalty B)
    (n d : ℕ) (U : Grid) (A : RankNumbers) (z : Rolling.Census) (x y D a r : ℕ) :
    (∑ i ∈ small n, ∑ u ∈ small n, padded n d U A B ⟨i,u,x,y,D⟩ z a r) =
      xyRow n d U A B z x y D a r := by
  unfold xyRow
  dsimp only
  split
  next ok =>
    simp_rw [padded_split hb n d U A z x y D a r _ _ ok]
    rw [switch_pairs]
    refine sum_congr rfl fun g _ => sum_congr rfl fun m _ => ?_
    rw [yRow,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ≤ openAt z a
    · unfold openAt at h
      simp only [xyTerm,openAt,h,if_true,xRow,sum_mul]
    · unfold openAt at h
      simp [xyTerm,openAt,h]
  next bad =>
    refine sum_eq_zero fun i _ => sum_eq_zero fun u _ => ?_
    have no : ¬ (axes d ⟨i,u,x,y,D⟩ z ∧ i ≤ openAt z a ∧
        r ≤ a+lateMarks d ⟨i,u,x,y,D⟩ z) := fun e => bad ⟨e.1,e.2.2⟩
    simp [padded,boxProduct,no]

def factored (n d : ℕ) (U : Grid) (A : RankNumbers) (B : SlotNumbers) (z : Rolling.Census) :=
  ∑ x ∈ small n, ∑ y ∈ small n, ∑ D ∈ small n,
    ∑ a ∈ range (z.a+1), ∑ r ∈ small n, xyRow n d U A B z x y D a r

theorem factored_eq {B : SlotNumbers} (hb : ByPenalty B)
    (d : ℕ) (T : Grid) (A : RankNumbers) (z : Rolling.Census) (hz : z.load ≤ n) :
    rollNum n d (menuNumbers n A B d) T (allCensus n) z =
      factored n d (reuseGrid n T) A B z := by
  rw [withdraw_sum (menu_head n d A B),census_cube,factored]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun D _ => ?_
  change (∑ i ∈ small n, ∑ u ∈ small n,
    if (Rolling.Census.mk i u x y D).load ≤ n then
      reuseGrid n T ⟨i,u,x,y,D⟩ * transferAt n d (menuNumbers n A B d) ⟨i,u,x,y,D⟩ z
    else 0) = _
  simp_rw [padded_transfer d _ A B _ z hz]
  rw [switch_pairs]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => padded_xy hb _ _ _ _ _ _ _ _ _ _

#print axioms factored_eq

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
