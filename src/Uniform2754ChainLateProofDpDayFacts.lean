import Uniform2754ChainLateProofDpRoutedBox
import Uniform2754ChainLateProofDpRoutedMember
import Uniform2754ChainLateProofDpDayCover
import Mathlib.Data.Finset.Max
import Uniform2754ChainLateProofDpStable
import Uniform2754ChainLateProofDpWeight
import Uniform2754ChainLateProofDpCharge
import Uniform2754ChainLateProofDpBlockPrice
import Uniform2754ChainLateProofDpTerminalInj
import Uniform2754ChainLateProofDpSlice
import Uniform2754ChainLateProofDpQuote
import Uniform2754ChainLateProofDpWeightPair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
section
section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000
variable (ok : ℕ → Node n j → Sample n j → Prop)
    (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j)

theorem box_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (w v : ℚ) (nw : 0 ≤ w) (nv : 0 ≤ v)
    (B : Finset (Node n j × ℚ))
    (hit : ∀ d ∈ U, ∃ e ∈ B, advances k p ok t b d e)
    (positive : ∀ e ∈ B, 0 ≤ e.2)
    (sub : ∀ e ∈ B, ∀ x y, inside e.1.cell.target e.1.cell.lane x y → inside X Y x y)
    (disj : ∀ x y, ∀ e ∈ B, inside e.1.cell.target e.1.cell.lane x y →
      ∀ f ∈ B, inside f.1.cell.target f.1.cell.lane x y → e = f)
    (cost : ∀ e ∈ B, e.2 * V (t+1) e.1.history ≤ w * v) :
    coversDay k p ok V t b U (boxMass X Y * (w * v)) := by
  refine ⟨B,fun e he => mul_nonneg (positive e he) (capacity_nn V _ _ nn),hit,?_⟩
  let value := fun e : Node n j × ℚ => e.2 * V (t+1) e.1.history
  have eq (e : Node n j × ℚ) : bill V t e =
      boxMass e.1.cell.target e.1.cell.lane * value e := by
    rw [bill,capacity,if_pos (show t+1 ≤ j from early)]
    unfold value
    ring
  simp_rw [eq]
  rw [←box_average X Y]
  refine disjoint_boxes B _ _ value _ ?nn disj ?cost
  case cost =>
    intro x y e he xy
    rw [if_pos (sub e he x y xy)]
    exact cost e he
  case nn =>
    intro x y
    split
    · exact mul_nonneg nw nv
    · exact le_rfl

#print axioms box_cover
end Ranked
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000
variable (ok : ℕ → Node n j → Sample n j → Prop)
    (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j)

theorem assignment_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (w v : ℚ) (nw : 0 ≤ w) (nv : 0 ≤ v) (kid : Sample n j → Node n j × ℚ)
    (hit : ∀ d ∈ U, advances k p ok t b d (kid d))
    (sub : ∀ d ∈ U, ∀ x y, inside (kid d).1.cell.target (kid d).1.cell.lane x y → inside X Y x y)
    (disj : ∀ d ∈ U, ∀ e ∈ U, ∀ x y,
      inside (kid d).1.cell.target (kid d).1.cell.lane x y →
      inside (kid e).1.cell.target (kid e).1.cell.lane x y → kid d = kid e)
    (cost : ∀ d ∈ U, (kid d).2 * V (t+1) (kid d).1.history ≤ w * v) :
    coversDay k p ok V t b U (boxMass X Y * (w * v)) := by
  let : DecidableEq (Node n j × ℚ) := Classical.typeDecidableEq _
  refine box_cover k p ok V t b early nn U X Y w v nw nv (U.image kid)
    (fun d m => ⟨_,mem_image_of_mem kid m,hit d m⟩) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨d,m,rfl⟩ := mem_image.mp hc
    exact (hit d m).1
  · intro c hc
    obtain ⟨d,m,rfl⟩ := mem_image.mp hc
    exact sub d m
  · intro x y c hc h f hf g
    obtain ⟨d,md,rfl⟩ := mem_image.mp hc
    obtain ⟨e,me,rfl⟩ := mem_image.mp hf
    exact disj d md e me x y h g
  · intro c hc
    obtain ⟨d,m,rfl⟩ := mem_image.mp hc
    exact cost d m

#print axioms assignment_cover
end Ranked
end StopCover
end

namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000
variable (ok : ℕ → Node n j → Sample n j → Prop)
    (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j)


/-- Samples sharing a child may use different debit factors. Keep the largest
edge weight within each child so the rectangle is charged just once. -/
theorem weighted_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (limit : ℚ) (nl : 0 ≤ limit) (kid : Sample n j → Node n j) (fee : Sample n j → ℚ)
    (hit : ∀ d ∈ U, advances k p ok t b d (kid d,fee d))
    (sub : ∀ d ∈ U, ∀ x y, inside (kid d).cell.target (kid d).cell.lane x y → inside X Y x y)
    (disj : ∀ d ∈ U, ∀ e ∈ U, ∀ x y,
      inside (kid d).cell.target (kid d).cell.lane x y →
      inside (kid e).cell.target (kid e).cell.lane x y → kid d = kid e)
    (cost : ∀ d ∈ U, boxMass X Y * (fee d * V (t+1) (kid d).history) ≤ limit) :
    coversDay k p ok V t b U limit := by
  by_cases empty : U = ∅
  · rw [empty]
    exact Pays.empty nl
  let group := fun c => U.filter (fun d => kid d = c)
  let best := fun c => if h : (group c).Nonempty then
    (exists_max_image (group c) fee h).choose else (nonempty_iff_ne_empty.mpr empty).choose
  have spec (d : Sample n j) (m : d ∈ U) :
      best (kid d) ∈ U ∧ kid (best (kid d)) = kid d ∧ fee d ≤ fee (best (kid d)) := by
    have md : d ∈ group (kid d) := mem_filter.mpr ⟨m,rfl⟩
    have ne : (group (kid d)).Nonempty := ⟨d,md⟩
    simp only [best,dif_pos ne]
    have h := (exists_max_image (group (kid d)) fee ne).choose_spec
    exact ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.1).2,h.2 d md⟩
  obtain ⟨e,me,top⟩ := exists_max_image U (fun d => fee d * V (t+1) (kid d).history)
    (nonempty_iff_ne_empty.mpr empty)
  let edge := fun d => (kid d,fee (best (kid d)))
  have h : coversDay k p ok V t b U (boxMass X Y * (fee e * V (t+1) (kid e).history)) := by
    refine assignment_cover k p ok V t b early nn U X Y _ _ (hit e me).1 (nn _ _) edge ?_ sub ?_ ?_
    · intro d m
      exact ⟨(hit _ (spec d m).1).1,(hit d m).2.1,(hit d m).2.2.trans
        (mul_le_mul_of_nonneg_right (spec d m).2.2 (zero_le_one.trans (carry_one _ _ _ _)))⟩
    · intro d m f mf x y hx hy
      unfold edge
      rw [disj d m f mf x y hx hy]
    · intro d m
      have le := top _ (spec d m).1
      rw [(spec d m).2.1] at le
      exact le
  exact Pays.mono h Subset.rfl (cost e me)

#print axioms weighted_cover
end Ranked
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {z : Trace n j}

theorem weight_add (t : ℕ) (S : Finset (Fin n)) {i : Fin n} (off : i ∉ S) :
    dayWeight k x y z t * (∏ l ∈ S, debitAt k x y z t l) * debitAt k x y z t i ≤
      daily k x y z t := by
  rw [mul_assoc,mul_comm (∏ l ∈ S, _),←prod_insert off]
  exact weight_daily _ _

theorem daily_pair_one (d : Fin (j+1)) (center : ∀ i ∈ (z d).1, together k x (y i) d.val)
    (q : Bool → Fin n) (a : Bool) (ne : q a ≠ q (!a))
    (i : Fin n) (off : i ∉ ({q a,q (!a)} : Finset _))
    (both : (z d).2 = insert i {q a,q (!a)})
    (fees : ∀ b, rawFactor k x (y (q b)) j (d.val+1) =
      (releaseFee (pairGap a a b (Event.turn x d.val) (Event.turn (y (q b)) d.val)).natAbs : ℚ)) :
    daily k x y z d.val ≤ (paidPair a (rebateAt k x y z d) (Event.turn x d.val)
      (Event.turn (y (q a)) d.val) (Event.turn (y (q (!a))) d.val) : ℚ) *
        rawFactor k x (y i) j (d.val+1) := by
  have extra : 1 < rawFactor k x (y (q (!a))) j (d.val+1) := by
    rw [fees]
    exact outer_extra a _ _
  have diff : (z d).2 \ {q a,q (!a)} = {i} := by
    ext l
    rw [both,mem_sdiff,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_right h.2,fun e => ⟨.inl e,by rwa [e]⟩⟩
  refine (restart_pair d center ne (by simp [both]) (by simp [both]) extra).trans_eq ?_
  simp only [diff,prod_singleton,fees,paidPair,innerGap,outerGap,Nat.cast_mul]
  split <;> simp

#print axioms weight_add
#print axioms daily_pair_one
end Ranked
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000
variable (ok : ℕ → Node n j → Sample n j → Prop)
    (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j)

theorem transition_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (g : Transition n)
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (target : stableAt k (t+1) X) (lanes : ∀ i, stableAt k (t+1) (Y i))
    (fixed : ∀ i ∉ revealed b g, Y i = b.cell.lane i)
    (insideXY : ∀ d ∈ U, inside X Y d.1 d.2.1)
    (hit : ∀ d ∈ U, d ∈ members k p ok (t+1) (child k t b g d))
    (allowance value : ℚ) (pos : 0 ≤ allowance * value)
    (eval : ∀ d ∈ U, closeCost j d.2.2.2 t * V (t+1) g.history = value)
    (pay : ∀ d ∈ U, boxMass X Y * (dayWeight k d.1 d.2.1 d.2.2.1 t * carryAt k t b d) ≤
      allowance * carryAt k (t+1) (child k t b g d) d) :
    coversDay k p ok V t b U (allowance * value) := by
  let c := child k t b g
  let fee := fun d => sampleFee k t d * carryAt k t b d / carryAt k (t+1) (c d) d
  have cp (d) : 0 < carryAt k (t+1) (c d) d := zero_lt_one.trans_le (carry_one _ _ _ _)
  refine weighted_cover k p ok V t b early nn U X Y _ pos c fee ?_
    (fun d m => child_sub k t b g d X Y target lanes fixed (insideXY d m))
    (fun d _ e _ => child_overlap k t b g d e) ?_
  · intro d m
    refine ⟨div_nonneg (mul_nonneg (sample_nn k t d) (zero_le_one.trans (carry_one _ _ _ _)))
      (cp d).le,hit d m,?_⟩
    exact le_of_eq (div_mul_cancel₀ _ (cp d).ne').symm
  · intro d m
    have nv : 0 ≤ value := by rw [←eval d m]; exact mul_nonneg (close_nn _ _ _) (nn _ _)
    have le := (div_le_iff₀ (cp d)).mpr (pay d m)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right le nv)
    rw [←eval d m]
    change boxMass X Y * (fee d * V (t+1) g.history) = _
    unfold fee sampleFee paymentAt
    ring

#print axioms transition_cover
end Ranked
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

theorem pay_slices {D : Type} (R : Sample n j → D → Prop) (cost : D → ℚ)
    (U : Finset (Sample n j)) (b : Node n j) (x : Ticket) (y : Bucket n)
    {t : ℕ} (ht : t < 46) (shape : Shape k t b x y) (rebate : Bool)
    (later : b.pair ≠ none → 0 < t)
    (v : Finset (Fin n) → ℕ → ℚ)
    (part : ∀ s : TurnSlice n, coherent t b s k rebate →
      Pays R cost (U.filter (fun d => s.accepts t b d)) (s.mass t b * (s.factor * v s.survivors s.mode))) :
    Pays R cost U (boxMass b.cell.target b.cell.lane *
      ((∑ S ∈ b.live.powerset, modeSum b.history.pending rebate (v S)) / 2^b.live.card)) := by
  refine pay_modes R cost U b x y ht shape rebate v ?_ ?_
  · intro empty S _ c
    let s : TurnSlice n := ⟨S,∅,0,(Event.path k x).site t,c,liveBits S c,1⟩
    have active : activeSet b = b.live := by simp [activeSet,empty,pairSet]
    have yes : coherent t b s k rebate := by
      refine ⟨zero_le_one,?_⟩
      intro d m _
      have a := m.1.1
      rw [shape.target] at a
      exact ⟨a _ le_rfl,.inl ⟨empty,rfl,rfl,rfl⟩⟩
    simpa only [surviving,filter_filter,TurnSlice.accepts,TurnSlice.mass,TurnSlice.target,
      TurnSlice.lane,s,active,one_mul] using part s yes
  · intro q pair S _ z
    let a := Event.turn x (t-1)
    let s : TurnSlice n := ⟨S,pendingJoin q a z.1 z.2.1,(outcome a z.1 z.2.1).val,
      (Event.path k x).site t,z.1,pairBits S (q a) (q (!a)) z,
      paidPair a rebate z.1 z.2.1 z.2.2⟩
    have active : activeSet b = insert (q a) (insert (q (!a)) b.live) := by
      rw [activeSet,pair,ordered_set q a]
      ext i
      simp only [mem_insert,mem_union,mem_singleton]
      tauto
    have ne : q a ≠ q (!a) := by
      have diff := (shape.pair q pair).1
      cases a; exact diff; exact diff.symm
    have yes : coherent t b s k rebate := by
      refine ⟨Nat.cast_nonneg _,?_⟩
      intro d m agree
      have target := m.1.1
      rw [shape.target] at target
      refine ⟨target _ le_rfl,.inr ⟨q,pair,?_⟩⟩
      have pos : 0 < t := later (by simp [pair])
      have prev : Event.turn d.1 (t-1) = a :=
        consecutive_turn k x d.1 _ (target _ (by omega)) (target _ (by omega))
      have first := agree.2.2 (q a) (by rw [active]; simp)
      have second := agree.2.2 (q (!a)) (by rw [active]; simp)
      simp only [s,pairBits,if_neg ne.symm] at first second
      dsimp only
      rw [prev,first,second]
      exact ⟨rfl,rfl,rfl⟩
    simpa only [surviving,filter_filter,TurnSlice.accepts,TurnSlice.mass,TurnSlice.target,
      TurnSlice.lane,s,active,pairCost] using part s yes

#print axioms pay_slices
end Ranked
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n : ℕ}
open CensusDp

variable (j t : ℕ) (rate : ℕ → ℕ → Bool → ℚ) (h : Hist) (i m : ℕ)
    (f : Output → ℚ) (C used : Finset (Fin n)) (c : Bool)

theorem fund_route {D E : Type} (R : D → E → Prop) (cost : E → ℚ) (U : Finset D) (w : ℚ)
    (O : Finset (Fin n)) (T : Action n → D → Prop)
    (part : ∀ act, Funds R cost U w (T act) (act.charge j t rate h i m f C used c))
    (cover : ∀ d ∈ U, actionOffered T c t h i m C O j d) :
    Pays R cost U (w * laneChoices j t rate h i m f (poolSet C O) used) := by
  refine fund_choices j t rate h i m f (poolSet C O) used (T .idle) (singles T)
    (doubles T c) ?_ ?_ ?_ cover
  · intro allow
    rw [←idle_charge j t rate h i m f C used c allow]
    exact part .idle
  · intro a ha _
    unfold directLanes
    dsimp only
    refine Funds.sum (poolSet C O a) (fun l => singles T a l) _ ?_
    intro l ml
    have eq := addition_of_mem C ha ml
    refine fund_direct (fun center hit => T (.single l center hit)) _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · simpa [Action.charge,Action.actionRate,Action.output,Action.extraLive,Action.code,
        Action.newCount,Action.nextPair,Action.hasExtra,Action.active,directMultiplier,eq]
        using part (.single l true true)
    · simpa [Action.charge,Action.actionRate,Action.output,Action.extraLive,Action.code,
        Action.newCount,Action.nextPair,Action.hasExtra,Action.active,directMultiplier,eq]
        using part (.single l false true)
    · simpa [Action.charge,Action.actionRate,Action.output,Action.extraLive,Action.code,
        Action.newCount,Action.nextPair,Action.hasExtra,Action.active,directMultiplier,eq]
        using part (.single l false false)
    · simpa [Action.charge,Action.actionRate,Action.output,Action.extraLive,Action.code,
        Action.newCount,Action.nextPair,Action.hasExtra,Action.active,directMultiplier,eq]
        using part (.single l true false)
  · intro a ha _ b hb _
    refine fund_pair j t rate h i m f (poolSet C O) used a b (doubles T c a b) ?_
    intro l ml q mq
    have paid := part (.duo (orderedPair c l q))
    rw [duo_charge,addition_of_mem C ha ml,addition_of_mem C hb (mem_erase.mp mq).2] at paid
    exact paid

#print axioms fund_route
end Ranked
end StopCover
end

section
section
namespace StopCover
namespace Ranked
variable {n : ℕ}
open CensusDp

variable (j t : ℕ) (rate : ℕ → ℕ → Bool → ℚ) (h : Hist) (i m : ℕ)
    (f : Output → ℚ) (C used : Finset (Fin n)) (c : Bool)

theorem Action.rate_nn (nn : ∀ u d v, 0 ≤ rate u d v) (act : Action n) :
    0 ≤ act.actionRate j t rate h C used c := by
  cases act with
  | idle => exact zero_le_one
  | single l b hit =>
    rw [actionRate]
    refine mul_nonneg (div_nonneg (nn _ _ _) (by norm_num)) ?_
    unfold directMultiplier
    split_ifs <;> norm_num
  | duo q => exact mul_nonneg (nn _ _ _) (nn _ _ _)

theorem Action.charge_nn (nn : ∀ u d v, 0 ≤ rate u d v) (pos : ∀ o, 0 ≤ f o)
    (act : Action n) : 0 ≤ act.charge j t rate h i m f C used c :=
  mul_nonneg (act.rate_nn _ _ _ _ _ _ _ nn) (pos _)

#print axioms Action.charge_nn
end Ranked
end StopCover
end

namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j) (s : TurnSlice n)
    (rate : ℕ → ℕ → Bool → ℚ) (act : Action n)

def sliceMembers :=
  (members k p (compatible k p coarse) e.val b).filter (fun d => s.accepts e.val b d)

def allowance :=
  s.mass e.val b * s.factor *
    act.actionRate j e.val rate b.history (prior b (lowerDate j e.val) e.val)
      (prior b 0 e.val) s.turn

def actionBound (d : Sample n j) :=
  boxMass (s.target e.val b) (routedLane k e b s act) *
      (dayWeight k d.1 d.2.1 d.2.2.1 e.val * carryAt k e.val b d) ≤
    allowance e b s rate act *
      carryAt k (e.val+1) (child k e.val b (routed coarse e b s act) d) d

def sliceEval (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (V : ℕ → Hist → ℚ) :=
  evaluateSet j e.val coarse price (V (e.val+1)) b.history b.cell.mask b.live s.survivors

theorem fund_action (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (hp : ∀ l d t last, 0 ≤ price l d t last)
    (prices : ∀ A : ℕ → Finset (Fin n), (∀ u > j, A u = ∅) → Prices j A price)
    (hj : j < 44) {rebate : Bool} (yes : coherent e.val b s k rebate)
    (V : ℕ → Hist → ℚ) (nn : ∀ t h, 0 ≤ V t h) (hr : ∀ u d v, 0 ≤ rate u d v)
    (pay : ∀ d ∈ sliceMembers k p coarse e b s, takesAt k p coarse e b act d →
      actionBound k coarse e b s rate act d) :
    Funds (advances k p (compatible k p coarse) e.val b) (bill V e.val)
      (sliceMembers k p coarse e b s) (s.mass e.val b * s.factor)
      (takesAt k p coarse e b act)
      (act.charge j e.val rate b.history s.survivors.card s.mode (sliceEval coarse e b s price V)
        (prior b (lowerDate j e.val) e.val) (prior b 0 e.val) s.turn) := by
  let U := (sliceMembers k p coarse e b s).filter (takesAt k p coarse e b act)
  let g := routed coarse e b s act
  let v := sliceEval coarse e b s price V (routedOutput e b s act)
  have pos : 0 ≤ allowance e b s rate act * v := by
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ yes.1) (act.rate_nn _ _ _ _ _ _ _ hr)) ?_
    · exact mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _)
    · unfold v sliceEval evaluateSet
      dsimp only
      split
      · exact mul_nonneg (hp _ _ _ _) (nn _ _)
      · exact nn _ _
  unfold Funds Action.charge
  rw [←mul_assoc]
  change coversDay k p (compatible k p coarse) V e.val b U (allowance e b s rate act * v)
  by_cases empty : U = ∅
  · rw [empty]; exact Pays.empty pos
  have boxes (d) (m : d ∈ U) :=
    routed_inside k coarse e b s act p hj yes d
      (mem_filter.mp (mem_filter.mp (mem_filter.mp m).1).1).2.1
      (mem_filter.mp (mem_filter.mp m).1).2 (mem_filter.mp m).2
  obtain ⟨d,md⟩ := nonempty_iff_ne_empty.mpr empty
  have move (d) (m : d ∈ U) :=
    routed_member k p coarse e b s act hj yes d (mem_filter.mp (mem_filter.mp m).1).1
      (mem_filter.mp (mem_filter.mp m).1).2 (mem_filter.mp m).2 price
      (prices _ (paid_off k p (mem_filter.mp (mem_filter.mp (mem_filter.mp m).1).1).1))
      (V (e.val+1))
  exact transition_cover k p _ V e.val b e.isLt nn U g _ _ (boxes d md).1 (boxes d md).2.1
    (routed_fixed k coarse e b s act) (fun d m => (boxes d m).2.2) (fun d m => (move d m).1)
    _ _ pos (fun d m => (move d m).2.symm)
    (fun d m => pay d (mem_filter.mp m).1 (mem_filter.mp m).2)

#print axioms fund_action
end Ranked
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j)
    (rate : ℕ → ℕ → Bool → ℚ)

def routeRebate := rebated j (CensusDp.base j) e.val b.history.flags

def routeBound :=
  ∀ s : TurnSlice n, coherent e.val b s k (routeRebate e b) →
    ∀ act d, d ∈ sliceMembers k p coarse e b s → takesAt k p coarse e b act d →
      actionBound k coarse e b s rate act d

theorem cover_routes (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (hp : ∀ l d t last, 0 ≤ price l d t last)
    (prices : ∀ A : ℕ → Finset (Fin n), (∀ u > j, A u = ∅) → Prices j A price)
    (hj : j < 44) (V : ℕ → Hist → ℚ) (nn : ∀ t h, 0 ≤ V t h)
    (hr : ∀ u d v, 0 ≤ rate u d v) (pay : routeBound k p coarse e b rate)
    (d : Sample n j) (mem : d ∈ members k p (compatible k p coarse) e.val b) :
    coversDay k p (compatible k p coarse) V e.val b (members k p (compatible k p coarse) e.val b)
      (boxMass b.cell.target b.cell.lane * quoteStep coarse rate price V e.val b) := by
  obtain ⟨u,a,w,desc⟩ := (mem_filter.mp mem).2.2 e.isLt.le
  have later (h : b.pair ≠ none) : 0 < e.val := by
    obtain ⟨q,pair⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨l,eq,_⟩ := (desc.2.2.1 q).mp pair
    omega
  let v := fun (S : Finset (Fin n)) (m : ℕ) =>
    laneChoices j e.val rate b.history S.card m
      (evaluateSet j e.val coarse price (V (e.val+1)) b.history b.cell.mask b.live S)
      (groups b e.val) (prior b 0 e.val)
  unfold coversDay
  refine pay_slices _ _ _ _ _ _ (by omega : e.val < 46) (shape_of_plan k w.2.1 desc)
    (routeRebate e b) later v ?_
  intro s yes
  rw [←mul_assoc]
  refine fund_route j e.val rate b.history s.survivors.card s.mode (sliceEval coarse e b s price V)
    (prior b (lowerDate j e.val) e.val) (prior b 0 e.val) s.turn _ _ (sliceMembers k p coarse e b s)
    _ (activeSet b) (takesAt k p coarse e b) ?_ ?_
  · exact fun act => fund_action k p coarse e b s rate act price hp prices hj yes V nn hr (pay s yes act)
  · intro z mz
    exact slice_offer k p coarse e b hj yes z (mem_filter.mp mz).1 (mem_filter.mp mz).2

#print axioms cover_routes
end Ranked
end StopCover
end

namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j)

variable (s : TurnSlice n) (act : Action n) (d : Sample n j)

def oldTurn := Event.turn d.1 (e.val-1)

def paidAt (q : Bool → Fin n) :=
  let a := oldTurn e d
  (paidPair a (rebateAt k d.1 d.2.1 d.2.2.1 e.castSucc) (Event.turn d.1 e.val)
    (Event.turn (d.2.1 (q a)) e.val) (Event.turn (d.2.1 (q (!a))) e.val) : ℚ)

structure DayFacts : Prop where
  center : ∀ i ∈ (d.2.2.1 e.castSucc).1, together k d.1 (d.2.1 i) e.val
  rest : (d.2.2.1 e.castSucc).2 = act.newLanes ∪ pairSet b.pair
  off : ∀ i ∈ act.newLanes, i ∉ pairSet b.pair
  pend : b.history.pending = b.pair.isSome
  rebate : rebateAt k d.1 d.2.1 d.2.2.1 e.castSucc = routeRebate e b
  none : b.pair = Option.none → s.factor = 1
  paid : ∀ q, b.pair = some q → s.factor = paidAt k e d q
  ne : ∀ q, b.pair = some q → q (oldTurn e d) ≠ q (!(oldTurn e d))
  fees : ∀ q, b.pair = some q → ∀ v,
    rawFactor k d.1 (d.2.1 (q v)) j (e.val+1) =
      (releaseFee (pairGap (oldTurn e d) (oldTurn e d) v (Event.turn d.1 e.val)
        (Event.turn (d.2.1 (q v)) e.val)).natAbs : ℚ)
  single : ∀ i c h, act = .single i c h →
    rawFactor k d.1 (d.2.1 i) j (e.val+1) = (if c || h then 1 else 2)

theorem day_facts (hj : j < 44) (yes : coherent e.val b s k (routeRebate e b))
    (mem : d ∈ sliceMembers k p coarse e b s) (pick : takesAt k p coarse e b act d) :
    DayFacts k e b s act d := by
  obtain ⟨u,a,w,desc,route⟩ := pick
  obtain ⟨m,acc⟩ := mem_filter.mp mem
  have mode := (yes.2 d (mem_filter.mp m).2.1 acc).2
  have shape := shape_of_plan k w.2.1 desc
  have flags : b.history.flags = flagsAt k d.1 d.2.1 d.2.2.1 e.val := by
    rw [desc.1]
    change flagsAt k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) (encode k _ _ a) e.val = _
    rw [w.2.2.1,flagsAt,funext (day_swap (k:=k) (x:=d.1) (y:=d.2.1) (z:=d.2.2.1) hj u)]
    rfl
  have rebate : rebateAt k d.1 d.2.1 d.2.2.1 e.castSucc = routeRebate e b := by
    rw [routeRebate,flags]; rfl
  refine ⟨?_,?_,?_,shape.pend,rebate,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [←w.2.2.1] at hi
    have same := (mem_filter.mp hi).2.2
    unfold together at same ⊢
    simpa only [Fin.coe_castSucc,rerankBucket,swapSite _ _ _ e.val (by omega)] using same
  · rw [←w.2.2.1,pair_set_eq desc.2.2.1]
    exact takes_restart w.2.1 route
  · intro i hi
    rw [←takes_fresh route] at hi
    rw [pair_set_eq desc.2.2.1]
    exact (mem_sdiff.mp hi).2
  · intro h
    rcases mode with m | ⟨q,pair,_⟩
    · exact m.2.2.2
    · simp [h] at pair
  · intro q pair
    rcases mode with m | ⟨l,eq,_,_,f⟩
    · simp [m.1] at pair
    · have same := Option.some.inj (eq.symm.trans pair)
      subst l
      rw [paidAt,rebate,acc.2.1]
      exact f
  · intro q pair
    have ne := (shape.pair q pair).1
    cases oldTurn e d; exact ne; exact ne.symm
  · intro q pair v
    obtain ⟨l,eq,hit⟩ := (desc.2.2.1 q).mp pair
    have f := pair_fees (x:=d.1) (y:=d.2.1) hj u a w.2.1 l q hit v
    rw [show l.val+2 = e.val+1 by omega,eq,show l.val = e.val-1 by omega] at f
    exact f
  · intro i c h eq
    subst act
    have obs := w.2.1.1 e
    rw [route.2.1,positiveAt] at obs
    rw [←swapFactor k d.1 (d.2.1 i) u.2 (fun l => u.1 l i) _ hj (by omega)]
    exact (direct_result j obs.1 c route.2.2).2

#print axioms day_facts
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
