import Uniform2754ChainLateProofDpBankTotal
import Uniform2754ChainLateProofDpDayFacts
import Uniform2754ChainLateProofDpRankDebit
import Uniform2754ChainLateProofDpSiteTurn
import Uniform2754ChainLateProofDpSamples
import Uniform2754ChainLateProofDpFiber
import Uniform2754ChainLateProofDpCompatible
import Uniform2754ChainLateProofDpActivation
import Uniform2754ChainLateProofDpTerminalSum
import Uniform2754ChainLateProofDpSchedule
import Uniform2754ChainLateProofDpLast
import Uniform2754ChainLateProofDpTerminalMasks
import Uniform2754ChainLateProofDpEvaluate
import Uniform2754ChainLateProofDpNode
import Uniform2754ChainLateProofDpBankPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
section
namespace StopCover

theorem point_nn (width t D : ℕ) (v : Bool) : 0 ≤ pointRate width t D v := by
  unfold pointRate
  refine le_trans ?_ (le_max_right _ _)
  split
  · positivity
  · exact le_rfl

theorem point_mono (width t D : ℕ) :
    pointRate width t D true ≤ pointRate width t D false := by
  unfold pointRate
  apply max_le_max le_rfl
  simp only [Bool.true_eq_false,false_and,if_false,true_and]
  split
  · positivity
  · exact le_rfl

namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile) (coarse : Bool)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
open CensusDp
set_option maxRecDepth 6000

def remaining (n j : ℕ) :=
  valueAt n j coarse (pointRate (Event.width k)) price p.recent p.high p.mid

def initialCost (n j : ℕ) :=
  binMean k n (fun i => remaining k p coarse price n j 0 (initialHistory i))

def DailyCover (n j : ℕ) :=
  ∀ t ≤ j, ∀ b, Contracts k p (compatible k p coarse)
    (remaining k p coarse price n j) t (b : Node n j)

theorem payments_bound (hj : j < 44) (hp : ∀ l d t b, 0 ≤ price l d t b)
    (cover : DailyCover k p coarse price n j) :
    avg (fun x => avg (fun y : Bucket n => payments k p j x y)) ≤
      initialCost k p coarse price n j :=
  node_cover k p (compatible k p coarse) hj (remaining k p coarse price n j)
    (value_nn _ _ _ _ _ _ _ _ (point_nn _) hp)
    (compatible_zero k p coarse) cover

theorem mass_bound (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (gridmem : p ∈ grid n)
    (hp : ∀ l d t b, 0 ≤ price l d t b) (cover : DailyCover k p coarse price n j) :
    mass (book k hn hj) p ≤ Load.unitCap k * initialCost k p coarse price n j :=
  (mass_payments k p hn long hj gridmem).trans
    (mul_le_mul_of_nonneg_left (payments_bound k p coarse price hj hp cover) (Load.capPos _))

#print axioms point_mono
#print axioms mass_bound
end Ranked
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

theorem witness_point {d : Sample n j} {u : Ranks (Fin n)} {a : Schedule n j}
    (w : witnesses k p d.1 d.2.1 d.2.2.1 d.2.2.2 u a)
    (hj : j < 44) {t : ℕ} (ht : t ≤ j) {i : Fin n}
    (m : i ∈ restart k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a t)
    (s : Site) {D : ℕ} (dist : rangeCase D)
    (far : distant ((Event.path k d.1).site t) s D)
    (v : Bool) (safe : v → previous d.2.2.1 i t = 0)
    (H : Ticket → Prop) (lane : H = inactive k (rerank k d.1 u.2)
      (rerankBucket k d.2.1 u i) (previous d.2.2.1 i t)) :
    probability (atSite k H t s) / debitAt k d.1 d.2.1 d.2.2.1 t i ≤
      probability H * pointRate (Event.width k) t D v := by
  obtain ⟨r,real⟩ := w.1
  have st : startsAt d.2.2.1 i t := by
    rw [←w.2.2.1]
    exact ⟨by omega,m⟩
  rw [debit_rank k _ _ _ hj u real st ht,lane]
  exact inactive_point w.2.1 w.2.2.1 ht (by omega) m s dist
    (by rw [swapSite _ _ _ _ (by omega)]; exact far) v safe

#print axioms witness_point
end Ranked
end StopCover
end

section
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp

theorem last_pending (plan : admissibleStops k x y a r) :
    1 < (restart k x y a j).card ↔ (restart k x y a j).card ≠ 0 := by
  have empty : fresh k x y a j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨d,hd,_⟩ := fresh_direct plan hi
    omega
  have eq := restart_count plan j
  rw [pending_count plan,empty,card_empty] at eq
  split at eq <;> omega

theorem final_state (plan : admissibleStops k x y a r) (long : 12 ≤ j) (coarse : Bool) :
    let h := stateAt coarse k x y a j
    h = finalHistory k x y (encode k x y a)
      (historySet (encode k x y a) (resetDate j) (j+1)).card h.bucket h.liveMasks h.deadMasks := by
  have early : startDate j < j := by unfold startDate CensusDp.base; split <;> omega
  have eq : startDate j = resetDate j := by
    unfold startDate resetDate CensusDp.base
    omega
  have last := counted_last plan (l:=resetDate j) (by omega)
  simp only [stateAt,registers,finalHistory,encode,Fin.val_last,if_neg (not_le.mpr (show resetDate j < j by omega)),
    last_pending plan,eq,last]
  congr 2 <;> exact Subsingleton.elim _ _

theorem schedule_final (plan : admissibleStops k x y a r) (long : 12 ≤ j)
    {p : Profile} {s : Finset (Fin n)} (real : realizes k x y p (encode k x y a) s)
    (coarse : Bool) {price : List ℕ → List ℕ → ℕ → Bool → ℚ}
    (hp : Prices j (eligibility k x y a) price) :
    let h := stateAt coarse k x y a j
    finalOp j price p.recent p.high p.mid h =
      finalWeight j h * closeCost j (eligibility k x y a) j := by
  let h := stateAt coarse k x y a j
  let C := retained k x y a j
  let A := eligibility k x y a
  have group : A j = if C.card ≤ 3 then C else ∅ := by
    rw [show A = eligibility k x y a from rfl,eligibility,dif_neg (lt_irrefl _),if_pos rfl]
    rfl
  have perm := terminal_masks (A:=A) (j:=j) h C rfl rfl rfl group
  have pr := hp j le_rfl (.inr rfl) _ _ perm
  rw [decide_eq_true (Eq.refl j)] at pr
  have fin := trace_finalOp long real h.bucket h.liveMasks h.deadMasks
    (live_length A (j/4) j C) price
  have eq : h = _ := final_state plan long coarse
  change finalOp j price p.recent p.high p.mid h = finalWeight j h * closeCost j A j
  rw [←pr,eq]
  exact fin

#print axioms schedule_final
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j)

variable (s : TurnSlice n) (d : Sample n j)

def lanePrice (i : Fin n) (t D : ℕ) :=
  laneRate (pointRate (Event.width k)) (addition (prior b (lowerDate j e.val) e.val) i)
    (prior b 0 e.val) t D i

def pointBound (i : Fin n) (t : ℕ) :=
  ∀ (z : Site) (D : ℕ), rangeCase D → distant ((Event.path k d.1).site t) z D →
    probability (atSite k (s.lane e.val b i) t z) / debitAt k d.1 d.2.1 d.2.2.1 t i ≤
      probability (s.lane e.val b i) * lanePrice k e b i t D

theorem route_point (hj : j < 44) (cell : withinCell e.val b.cell d)
    (u : Ranks (Fin n)) (w : witnesses k p d.1 d.2.1 d.2.2.1 d.2.2.2 u a)
    (desc : describes k coarse e.val b (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a d.2.2.1)
    {t : ℕ} (ht : t ≤ j) {i : Fin n}
    (hit : i ∈ restart k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a t)
    (off : i ∉ occupied k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a e.val)
    (prev : previous d.2.2.1 i t = previous d.2.2.1 i e.val) :
    pointBound k e b s d i t := by
  have outside : i ∉ activeSet b := by
    rw [activeSet,desc.2.1,pair_set_eq desc.2.2.1]
    exact off
  intro z D dist far
  unfold lanePrice laneRate
  refine witness_point k p w hj ht hit z dist far _ ?_ _ ?_
  · intro virgin
    have unused := (of_decide_eq_true virgin).2
    rw [prior_eq k desc w.2.2.1 cell.2.1] at unused
    rw [prev,←w.2.2.1]
    exact unused_first unused
  · rw [slice_off _ _ _ _ outside,desc.2.2.2.2 i,prev,if_neg]
    rw [desc.2.1]
    exact off

theorem single_point (hj : j < 44) (mem : d ∈ sliceMembers k p coarse e b s)
    {i : Fin n} {c h : Bool} (pick : takesAt k p coarse e b (.single i c h) d) :
    pointBound k e b s d i e.val ∧ stableAt k e.val (s.lane e.val b i) := by
  obtain ⟨u,a,w,desc,route⟩ := pick
  have m : i ∈ fresh k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a e.val := by
    rw [route.1]; exact mem_singleton_self _
  exact ⟨route_point k p coarse e b s d hj (mem_filter.mp (mem_filter.mp mem).1).2.1
    u w desc e.isLt.le (mem_sdiff.mp m).1 (fresh_off m) rfl,
    (slice_stable k coarse e b s _ desc route).2.2 i (mem_singleton_self _)⟩

theorem duo_point (hj : j < 44) (mem : d ∈ sliceMembers k p coarse e b s)
    {q : Bool → Fin n} (pick : takesAt k p coarse e b (.duo q) d) :
    q false ≠ q true ∧ ∀ v, pointBound k e b s d (q v) (e.val+1) := by
  obtain ⟨u,a,w,desc,route⟩ := pick
  obtain ⟨ne,both⟩ := pairRestart w.2.1 e route.2
  refine ⟨ne,?_⟩
  intro v
  have hit := (both v).2
  refine route_point k p coarse e b s d hj (mem_filter.mp (mem_filter.mp mem).1).2.1
    u w desc e.isLt hit (next_off w.2.1 hit) ?_
  rw [←w.2.2.1]
  exact next_previous w.2.1 hit

#print axioms single_point
#print axioms duo_point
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

variable (s : TurnSlice n) (d : Sample n j)

theorem single_mass {i : Fin n} (c h : Bool) (ht : e.val < 46)
    (site : (Event.path k d.1).site e.val = s.site)
    (pt : pointBound k e b s d i e.val) (st : stableAt k e.val (s.lane e.val b i)) :
    boxMass (s.target e.val b) (routedLane k e b s (.single i c h)) /
        debitAt k d.1 d.2.1 d.2.2.1 e.val i ≤
      s.mass e.val b * (lanePrice k e b i e.val (if c then 2049 else 1024) / 2) := by
  have far : distant ((Event.path k d.1).site e.val) (directPoint s.site s.turn c)
      (if c then 2049 else 1024) := by
    rw [site]
    cases c
    · exact alternateFar _ _
    · change distant s.site s.site 2049
      have f : forward s.site s.site = 0 := by unfold forward; omega
      exact ⟨le_rfl,.inl f,.inl f⟩
  exact box_replace _ _ i _ _ _ (site_turn_le k st ht _ (directLaneTurn s.turn c h) _
    (zero_lt_one.trans_le (debit_one _ _ _ _ _ _)) _
    (pt _ _ (by cases c <;> simp [rangeCase]) far))

theorem duo_mass {q : Bool → Fin n} (ne : q false ≠ q true)
    (site : (Event.path k d.1).site e.val = s.site) (turn : Event.turn d.1 e.val = s.turn)
    (pt : ∀ v, pointBound k e b s d (q v) (e.val+1)) :
    let debit := debitAt k d.1 d.2.1 d.2.2.1 (e.val+1)
    boxMass (s.target e.val b) (routedLane k e b s (.duo q)) /
        (debit (q s.turn) * debit (q (!s.turn))) ≤
      s.mass e.val b * (lanePrice k e b (q s.turn) (e.val+1) 1024 *
        lanePrice k e b (q (!s.turn)) (e.val+1) 1023) := by
  have far (v : Bool) := pairFar (Event.path k d.1) e.val v
  change (Event.path k d.1).dir e.val = s.turn at turn
  have inner := far s.turn
  have outer := far (!s.turn)
  simp only [Sibling,site,turn,if_pos rfl,Bool.not_eq_self,if_false] at inner outer
  have diff : q s.turn ≠ q (!s.turn) := by cases s.turn; exact ne; exact ne.symm
  exact box_replace_two _ _ _ _ diff _ _ _ _ _ _
    (zero_le_one.trans (debit_one _ _ _ _ _ _)) (point_nn _ _ _ _)
    (pt s.turn _ _ (.inr (.inl rfl)) inner) (pt (!s.turn) _ _ (.inr (.inr rfl)) outer)

#print axioms single_mass
#print axioms duo_mass
end Ranked
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable {e : Fin j} {b : Node n j} {s : TurnSlice n} {act : Action n} {d : Sample n j}

theorem no_extra_fee (f : DayFacts k e b s act d) (empty : act.newLanes = ∅) :
    dayWeight k d.1 d.2.1 d.2.2.1 e.val * carryAt k e.val b d ≤ s.factor := by
  have rest := f.rest
  rw [empty,empty_union] at rest
  rw [carryAt,if_pos e.isLt.le]
  cases pair : b.pair with
  | none =>
    rw [f.none pair]
    exact weight_empty e.castSucc f.center (by simpa [pair,pairSet] using rest) _
  | some q =>
    rw [f.paid q pair]
    exact weight_pair e.castSucc f.center q (oldTurn e d) (f.ne q pair)
      (by rw [rest,pair,ordered_set]) (f.fees q pair) _

theorem single_fee {i : Fin n} {c h : Bool} (f : DayFacts k e b s (.single i c h) d) :
    dayWeight k d.1 d.2.1 d.2.2.1 e.val * carryAt k e.val b d *
      debitAt k d.1 d.2.1 d.2.2.1 e.val i ≤
      s.factor * directMultiplier j e.val b.history c h := by
  have off := f.off i (mem_singleton_self i)
  have rest : (d.2.2.1 e.castSucc).2 = insert i (pairSet b.pair) := by
    rw [f.rest,Action.newLanes,singleton_union]
  rw [carryAt,if_pos e.isLt.le]
  refine (weight_add _ _ off).trans ?_
  have raw := f.single i c h rfl
  cases pair : b.pair with
  | none =>
    have eq : (d.2.2.1 e.castSucc).2 = {i} := by simpa [pair,pairSet] using rest
    refine (restart_one e.castSucc f.center eq).trans ?_
    rw [f.none pair,one_mul,f.rebate,Fin.coe_castSucc,raw,directMultiplier,f.pend,pair]
    unfold routeRebate
    split_ifs <;> simp_all
  | some q =>
    rw [pair,ordered_set q (oldTurn e d)] at off rest
    refine (daily_pair_one e.castSucc f.center q (oldTurn e d) (f.ne q pair)
      i off rest (f.fees q pair)).trans_eq ?_
    rw [f.paid q pair,Fin.coe_castSucc,raw,directMultiplier,f.pend,pair]
    simp [paidAt]

#print axioms no_extra_fee
#print axioms single_fee
end Ranked
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

def exactNode (d : Sample n j) : Node n j :=
  ⟨⟨fun v => v = d.1,fun i v => v = d.2.1 i,d.2.2.1,d.2.2.2⟩,
    ∅,none,initialHistory 0⟩

theorem exact_capacity (V : ℕ → Hist → ℚ) (d : Sample n j) :
    capacity V (j+1) (exactNode d) = atomMass d := by
  have eq (x : Ticket) (y : Bucket n) :
      inside (exactNode d).cell.target (exactNode d).cell.lane x y ↔ x = d.1 ∧ y = d.2.1 :=
    and_congr_right' funext_iff.symm
  simp only [capacity,Nat.not_succ_le_self,if_false]
  rw [←box_average]
  simp_rw [eq]
  simp [avg,atomMass,ite_and,←Finset.sum_div]

theorem last_contract (ok : ℕ → Node n j → Sample n j → Prop)
    (done : ∀ d, ok (j+1) (exactNode d) d) (V : ℕ → Hist → ℚ) (b : Node n j)
    (bound : (∑ d ∈ members k p ok j b, (sampleFee k j d * carryAt k j b d) * atomMass d) ≤ capacity V j b) :
    Contracts k p ok V j b := by
  let U := members k p ok j b
  let f := fun d : Sample n j => (exactNode d,(sampleFee k j d * carryAt k j b d))
  let : DecidableEq (Node n j × ℚ) := Classical.typeDecidableEq _
  refine ⟨U.image f,?_,?_,?_⟩
  · intro c hc
    obtain ⟨d,_,rfl⟩ := mem_image.mp hc
    exact mul_nonneg (sample_nn k _ _) (zero_le_one.trans (carry_one k _ _ _))
  · intro d hd
    refine ⟨f d,mem_image_of_mem _ hd,mem_filter.mpr ⟨(mem_filter.mp hd).1,?_,done d⟩,by rw [carry_end,mul_one]⟩
    exact ⟨⟨rfl,fun _ => rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  · refine le_trans ?_ bound
    have pay := sum_cover (U.image f) U (fun d => {f d})
      (fun c => c.2 * capacity V (j+1) c.1)
      (fun d _ => (sampleFee k j d * carryAt k j b d) * atomMass d)
      (fun d _ _ _ => mul_nonneg (mul_nonneg (sample_nn k _ d) (zero_le_one.trans (carry_one k _ _ _))) (atom_nn d)) (by
        intro c hc
        obtain ⟨d,m,rfl⟩ := mem_image.mp hc
        exact ⟨d,m,mem_singleton_self _,by simp [f,exact_capacity]⟩)
    simpa only [sum_singleton] using pay

#print axioms last_contract
end Ranked
end StopCover
end

section
section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

theorem close_crowd (long : 12 ≤ j) (hj : j < 44) (coarse : Bool)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (hp : ∀ A : ℕ → Finset (Fin n), (∀ t > j, A t = ∅) → Prices j A price)
    (V : ℕ → Hist → ℚ) (nn : ∀ h, 0 ≤ V j h)
    (last : V j = finalOp j price p.recent p.high p.mid) (b : Node n j) :
    Contracts k p (compatible k p coarse) V j b := by
  refine last_contract k p _ (fun _ h => (Nat.not_succ_le_self _ h).elim) V b ?_
  change (∑ d ∈ crowd k p coarse b, sampleFee k j d * carryAt k j b d * atomMass d) ≤ _
  simp only [capacity,le_refl,if_true]
  by_cases empty : crowd k p coarse b = ∅
  · rw [empty,sum_empty]
    exact mul_nonneg (mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _)) (nn _)
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr empty
  refine (terminal_sum k p coarse b long hj e he).trans (le_of_eq ?_)
  obtain ⟨u,a,h,desc⟩ := (mem_filter.mp he).2.2 le_rfl
  obtain ⟨⟨s,real⟩,plan,z,A⟩ := h
  have prices := hp e.2.2.2 (paid_off k p (d:=e) (mem_filter.mp he).1)
  rw [←z] at real
  rw [←A] at prices
  rw [desc.1,last,←A,schedule_final plan long real coarse prices]

#print axioms close_crowd
end Ranked
end StopCover
end

namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool) (price : List ℕ → List ℕ → ℕ → Bool → ℚ)

theorem daily_of_early (long : 12 ≤ j) (hj : j < 44) (hp : ∀ l d t b, 0 ≤ price l d t b)
    (prices : ∀ A : ℕ → Finset (Fin n), (∀ t > j, A t = ∅) → Prices j A price)
    (step : ∀ t < j, ∀ b : Node n j, Contracts k p (compatible k p coarse)
      (remaining k p coarse price n j) t b) :
    DailyCover k p coarse price n j := by
  intro t ht b
  rcases ht.eq_or_lt with rfl|early
  · exact close_crowd k p long hj coarse price prices _
      (value_nn _ _ _ _ _ _ _ _ (point_nn _) hp _) (value_last _ _ _ _ _ _ _ _) b
  · exact step t early b

#print axioms daily_of_early
end Ranked
end StopCover
end

section
section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j)

theorem carry_none (s : TurnSlice n) (act : Action n) (d : Sample n j)
    (no : act.nextPair = none) :
    carryAt k (e.val+1) (child k e.val b (routed coarse e b s act) d) d = 1 := by
  simp [carryAt,child,routed,no,pairSet]

theorem carry_duo (s : TurnSlice n) (q : Bool → Fin n) (d : Sample n j)
    (ne : q false ≠ q true) :
    let debit := debitAt k d.1 d.2.1 d.2.2.1 (e.val+1)
    carryAt k (e.val+1) (child k e.val b (routed coarse e b s (.duo q)) d) d =
      debit (q s.turn) * debit (q (!s.turn)) := by
  have diff : q s.turn ≠ q (!s.turn) := by cases s.turn; exact ne; exact ne.symm
  rw [carryAt,if_pos (show e.val+1 ≤ j from e.isLt)]
  change (∏ i ∈ pairSet (some q), _) = _
  rw [ordered_set q s.turn,prod_insert (by simpa using diff),prod_singleton]

theorem route_bound (hj : j < 44) : routeBound k p coarse e b (pointRate (Event.width k)) := by
  intro s yes act d mem pick
  have facts := day_facts k p coarse e b s act d hj yes mem pick
  have acc := (mem_filter.mp mem).2
  have site := (yes.2 d (mem_filter.mp (mem_filter.mp mem).1).2.1 acc).1
  have nn (a : Action n) :
      0 ≤ boxMass (s.target e.val b) (routedLane k e b s a) :=
    mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _)
  unfold actionBound allowance
  cases act with
  | idle =>
    rw [carry_none k coarse e b s .idle d rfl,Action.actionRate,mul_one,mul_one]
    exact mul_le_mul_of_nonneg_left (no_extra_fee k facts rfl) (nn .idle)
  | single i c h =>
    obtain ⟨pt,stable⟩ := single_point k p coarse e b s d hj mem pick
    have pos : 0 ≤ directMultiplier j e.val b.history c h := by
      unfold directMultiplier; split_ifs <;> norm_num
    have bound := direct_cost (nn (.single i c h)) (mul_nonneg yes.1 pos)
      (zero_lt_one.trans_le (debit_one _ _ _ _ _ _))
      (single_mass k e b s d c h (by omega) site pt stable) (single_fee k facts)
    rw [carry_none k coarse e b s (.single i c h) d rfl,mul_one,Action.actionRate]
    refine bound.trans_eq ?_
    unfold lanePrice
    ring
  | duo q =>
    obtain ⟨ne,pt⟩ := duo_point k p coarse e b s d hj mem pick
    have bound := ordered_cost (nn (.duo q)) yes.1
      (mul_pos (zero_lt_one.trans_le (debit_one _ _ _ _ _ _))
        (zero_lt_one.trans_le (debit_one _ _ _ _ _ _)))
      (duo_mass k e b s d ne site acc.2.1 pt) (no_extra_fee k facts rfl)
    rw [carry_duo k coarse e b s q d ne,Action.actionRate]
    refine bound.trans_eq ?_
    unfold lanePrice
    ring

#print axioms route_bound
end Ranked
end StopCover
end

namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool)

theorem priced_daily (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (hp : ∀ l d t last, 0 ≤ price l d t last)
    (prices : ∀ A : ℕ → Finset (Fin n), (∀ u > j, A u = ∅) → Prices j A price)
    (long : 12 ≤ j) (hj : j < 44) :
    DailyCover k p coarse price n j := by
  refine daily_of_early k p coarse price long hj hp prices ?_
  intro t ht b
  let V := remaining k p coarse price n j
  have nn : ∀ u h, 0 ≤ V u h :=
    value_nn _ _ _ _ _ _ _ _ (point_nn _) hp
  refine contract_of_quote k p coarse (pointRate (Event.width k)) price V t b ht
    (point_nn _) (point_mono _) hp nn (value_next _ _ _ _ _ _ _ _ ht) ?_
  exact cover_routes k p coarse ⟨t,ht⟩ b _ price hp prices hj V nn (point_nn _)
    (route_bound k p coarse ⟨t,ht⟩ b hj)

theorem priced_mass (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (hp : ∀ l d t last, 0 ≤ price l d t last)
    (prices : ∀ A : ℕ → Finset (Fin n), (∀ u > j, A u = ∅) → Prices j A price)
    (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (gridmem : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k * initialCost k p coarse price n j :=
  mass_bound k p coarse price hn long hj gridmem hp
    (priced_daily k p coarse price hp prices long hj)

theorem census_daily (long : 12 ≤ j) (hj : j < 44) :
    DailyCover k p coarse censusPrice n j :=
  priced_daily k p coarse censusPrice censusPrice_nn (census_prices hj) long hj

theorem census_mass (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (gridmem : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k * initialCost k p coarse censusPrice n j :=
  priced_mass k p coarse censusPrice censusPrice_nn (census_prices hj) hn long hj gridmem

#print axioms priced_mass
#print axioms census_daily
#print axioms census_mass
end Ranked
end StopCover
end

section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool)

theorem bank_mass {banks : ℕ → Bank} (h : bankColumns banks)
    (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (gridmem : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k * initialCost k p coarse (bankCost banks) n j :=
  priced_mass k p coarse (bankCost banks) (bankCost_nn banks) (bank_prices h hj)
    hn long hj gridmem

#print axioms bank_mass
end Ranked
end StopCover
end

namespace StopCover

theorem wordBank_columns : bankColumns wordBank :=
  fun b _ => ⟨_,wordBank_counts b⟩

theorem bankCost_wordBank : bankCost wordBank = censusPrice := by
  funext l d t last
  exact wordBank_price (t/4) (l ++ d) (CensusDp.failWord t last)

#print axioms bankCost_wordBank

namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile) (coarse : Bool)

theorem wordBank_mass (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (gridmem : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k * initialCost k p coarse (bankCost wordBank) n j :=
  bank_mass k p coarse wordBank_columns hn long hj gridmem

#print axioms wordBank_mass
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
