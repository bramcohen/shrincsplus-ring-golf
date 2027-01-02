import Uniform2754ChainLateProofDpRouted
import Uniform2754ChainLateProofDpPrior
import Uniform2754ChainLateProofDpPrefixWords
import Uniform2754ChainLateProofDpDayCover
import Uniform2754ChainLateProofDpSlice
import Uniform2754ChainLateProofDpCharge
import Uniform2754ChainLateProofDpRoutedBox
import Uniform2754ChainLateProofDpTransitionCover
import Uniform2754ChainLateProofDpBlockPrice
import Uniform2754ChainLateProofDpTerminalInj
import Uniform2754ChainLateProofDpWeightAdd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j) (s : TurnSlice n)
    (act : Action n)

theorem routed_member (hj : j < 44) {rebate : Bool} (yes : coherent e.val b s k rebate)
    (d : Sample n j) (mem : d ∈ members k p (compatible k p coarse) e.val b)
    (accept : s.accepts e.val b d) (pick : takesAt k p coarse e b act d)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (hp : Prices j d.2.2.2 price)
    (cont : Hist → ℚ) :
    let g := routed coarse e b s act
    d ∈ members k p (compatible k p coarse) (e.val+1) (child k e.val b g d) ∧
    evaluateSet j e.val coarse price cont b.history b.cell.mask b.live s.survivors
      (routedOutput e b s act) = closeCost j d.2.2.2 e.val * cont g.history := by
  obtain ⟨u,a,w,desc,route⟩ := pick
  have cell := (mem_filter.mp mem).2.1
  have ht := lt_trans e.isLt hj
  have shape := shape_of_plan k w.2.1 desc
  have res := slice_resolution ht u w.2.1 shape.pend desc.2.2.1 accept (yes.2 d cell accept).2
  have surv := slice_survive ht u desc.2.1 accept
  have past : ∀ l < e.val, b.cell.mask l =
      eligibility k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a l := by
    rw [w.2.2.2]
    exact fun l h => (cell.2.2 l h).symm
  obtain ⟨rest,live,pair,mask,outEq,hist⟩ :=
    route_facts k coarse e b s act w.2.1 desc w.2.2.1 cell.2.1 past route res surv
  refine ⟨child_member k p e.isLt hj _ d mem u w desc rest live pair ?_ hist,?_⟩
  · rw [mask,w.2.2.2]
  · rw [←w.2.2.2] at hp
    rw [prefix_evaluate past,outEq,hist,surv,desc.2.1,desc.1,←w.2.2.2]
    exact evaluate_schedule w.2.1 e.isLt coarse hp cont

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (V : ℕ → Hist → ℚ)
    (t : ℕ) (b : Node n j)

def quoteStep :=
  laneStep j t rate b.history (groups b t) (prior b 0 t) coarse price (V (t+1))
    b.cell.mask b.live

theorem quote_le (early : t < j) (hr : ∀ u d v, 0 ≤ rate u d v)
    (mono : ∀ u d, rate u d true ≤ rate u d false) (hp : ∀ l d u v, 0 ≤ price l d u v)
    (nn : ∀ u h, 0 ≤ V u h) (d : Sample n j)
    (m : d ∈ members k p (compatible k p coarse) t b) :
    quoteStep coarse rate price V t b ≤ stepOp n j t coarse rate price (V (t+1)) b.history := by
  obtain ⟨_,cell,ok⟩ := mem_filter.mp m
  obtain ⟨u,a,w,desc⟩ := ok early.le
  have h := schedule_step w.2.1 early.le coarse rate price (V (t+1)) hr mono hp (nn _)
  have e : ∀ v < t, b.cell.mask v =
      eligibility k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a v := by
    intro v hv
    rw [w.2.2.2,cell.2.2 v hv]
  unfold quoteStep
  rw [groups_eq k desc w.2.2.1 cell.2.1,prior_eq k desc w.2.2.1 cell.2.1,desc.1,desc.2.1]
  unfold laneStep
  simp_rw [prefix_evaluate e]
  exact h

theorem contract_of_quote (early : t < j) (hr : ∀ u d v, 0 ≤ rate u d v)
    (mono : ∀ u d, rate u d true ≤ rate u d false) (hp : ∀ l d u v, 0 ≤ price l d u v)
    (nn : ∀ u h, 0 ≤ V u h) (step : V t = stepOp n j t coarse rate price (V (t+1)))
    (part : ∀ d ∈ members k p (compatible k p coarse) t b,
      coversDay k p (compatible k p coarse) V t b (members k p (compatible k p coarse) t b)
        (boxMass b.cell.target b.cell.lane * quoteStep coarse rate price V t b)) :
    Contracts k p (compatible k p coarse) V t b := by
  by_cases empty : members k p (compatible k p coarse) t b = ∅
  · exact contracts_empty k p _ V t b nn empty
  obtain ⟨d,m⟩ := nonempty_iff_ne_empty.mpr empty
  apply contracts_of_cover
  refine Pays.mono (part d m) Subset.rfl ?_
  rw [capacity,if_pos early.le,step]
  exact mul_le_mul_of_nonneg_left (quote_le k p coarse rate price V t b early hr mono hp nn d m)
    (mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _))

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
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

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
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

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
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

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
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

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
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

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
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

end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
