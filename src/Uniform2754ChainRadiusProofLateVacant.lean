import Uniform2754ChainRadiusProofLateTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

open Pilot PairMenu

structure Compatible (c : Context) (j w : ℕ) : Prop where
  load : c.load = 3
  common : c.common = 2
  extra : c.extra = 0
  dark : c.dark = 3-j
  recent : c.recent - ages c.blocks = 1-j
  active : c.active = j
  radius : c.radius = 2
  occupancy : PairMenu.occupancy c.blocks = 2
  weight : PairMenu.factor c.blocks * 2^22 = (w:ℚ)

theorem compatibleFormula {c : Context} {j w : ℕ} (h : Compatible c j w)
    (far : Bool) (ns : List ℕ) (l : Cards) (short : (input 0 far ns []).length=2)
    (ok : availableCards l.reverse) :
    PackedRow.finalPrice c 0 far ns [] l =
      w * lateValue j (input 0 far ns []) l := by
  by_cases small : l.length ≤ 2
  · have ready : availableCards [] := by simp [availableCards]
    have fr (l' : Cards) : finalRates c 2 l.length l' =
        finalRates (Pilot.actual 0).ctx 2 l.length l' := by
      cases l' with
      | nil => rfl
      | cons t ts =>
        rw [finalRates,h.load,h.radius]
        rfl
    unfold PackedRow.finalPrice listPrice lateValue
    dsimp only
    rw [if_pos ⟨ready,ok⟩,List.length_reverse,short,if_pos small,h.common,h.extra,h.load,
      fullEval _ h.occupancy _ small,h.recent,h.dark,h.active,fr,←h.weight]
    ring
  rw [aboveLimit _ h.common h.extra _ _ _ (not_le.mp small),lateValue,if_neg small,mul_zero]

theorem traceScale (ds : List (Fin 4)) (w : ℚ) (G : Cards → ℚ) :
    trace ds (fun a => w * G a) = w * trace ds G := by
  induction ds generalizing G with
  | nil => rfl
  | cons i ds ih =>
    rw [trace,trace,ih (fun b => G (A i::b)),ih (fun b => G (B i::B i::b))]
    ring

theorem compatibleFee {c : Context} {j w : ℕ} (h : Compatible c j w)
    (v : Mask) (b : Fin 4 → ℕ) (far : Bool) (ns : List ℕ)
    (short : (input 0 far ns []).length=2) :
    atLate c v b far ns =
      w * trace (slots (fun i => i ∈ v)) (lateValue j (input 0 far ns [])) := by
  have start : earlySlots {0} 0 [0,1,2,3] = [] := by simp [earlySlots,Witness.suffix]
  unfold atLate PackedRow.oneMask
  rw [start,stackList,h.load,←traceScale]
  exact (squash (fun i => i ∈ v) (PackedRow.finalPrice c 0 far ns [])
    (aboveLimit _ h.common h.extra far ns)).trans (traceEq _ _ _ (fun l hl =>
      compatibleFormula h far ns l short hl))

theorem compatibleBill {c : Cell} {j w : ℕ} (h : Compatible c.ctx j w)
    (wh : c.withheldCount=0) (lim : c.limit=1) (v : Mask) :
    max 0 (c.bill 3 0 {0} v (program 3 0)) = w * menuPrice 0 {0} startG choiceR v 0 j := by
  rw [Cell.bill,wh,lim,shrinkLate _ h.common,compatibleFee h _ _ false _ (by rfl),
    compatibleFee h _ _ true _ (by rfl),menuEq,value,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  congr 1
  ring

#print axioms compatibleBill

def base3 (g : Fin 3 → Status) (r : Fin 3 → Choice) :=
  stats 0 g r (afterwards 7 g defer r) (univ \ Cohorts.live (afterwards 7 g defer r))
def head3 (r : Fin 3 → Choice) (u : Data8) (j : ℕ) :=
  adjust (radiusAt r) (dataCell 0 r u j)

structure Family (g : Fin 3 → Status) (r : Fin 3 → Choice) (w : ℕ) : Prop where
  domain : Paired.History2754Arrival.domain 7 g
  live : (Cohorts.live (afterwards 7 g defer r)).card = 1
  muted : (mutedSet r).card = 0
  count : base3 g r .count = 2
  shared : base3 g r .shared = 2
  balance : (base3 g r) .age = ages (head3 r (base3 g r) 0).ctx.blocks
  occupancy : PairMenu.occupancy (head3 r (base3 g r) 0).ctx.blocks = 2
  weight : PairMenu.factor (head3 r (base3 g r) 0).ctx.blocks * 2^22 = (w:ℚ)

variable {g3 : Fin 3 → Status} {r3 : Fin 3 → Choice} {w : ℕ}
theorem familyMenu (h : Family g3 r3 w) (j : ℕ) (v : Mask) :
    menuPrice 0 {0} g3 r3 v 0 j = w * menuPrice 0 {0} startG choiceR v 0 j := by
  have eq : menuPrice 0 {0} g3 r3 v 0 j =
      max 0 ((head3 r3 (base3 g3 r3) j).bill 3 0 {0} v (program 3 0)) := by
    simp only [menuPrice,head3,base3,Prod.snd_zero,tsub_zero]
  rw [eq]
  apply compatibleBill
  · refine ⟨rfl,h.shared,?_,rfl,?_,rfl,?_,h.occupancy,h.weight⟩
    · change base3 g3 r3 .count - base3 g3 r3 .shared = 0
      rw [h.count,h.shared]
    · change 3-j-base3 g3 r3 .count + base3 g3 r3 .age -
        ages (head3 r3 (base3 g3 r3) 0).ctx.blocks = 1-j
      rw [h.count,h.balance]
      omega
    · change radiusAt r3 = 2
      rw [radiusAt,if_pos h.muted]
  · change (∑ i,withheld 0 (r3 i)) = 0
    rw [Sparse.totalDebit,h.muted]
    simp [Sparse.debit]
  · change (if 3-base3 g3 r3 .count ≤ 5 then 3-base3 g3 r3 .count else
      min 3 (blockLimit (3-base3 g3 r3 .count))) = 1
    rw [h.count]
    rfl

theorem familyPrice (h : Family g3 r3 w) (u : ℕ) (v : Mask) :
    priceRow u 0 {0} g3 r3 v 0 = w * priceRow u 0 {0} startG choiceR v 0 := by
  rw [reachedDot _ _ h.domain (emptyReached _ _) (by exact Nat.zero_lt_succ 25),
      reachedDot _ _ dom (emptyReached _ _) (by exact Nat.zero_lt_succ 25),
      h.live,show (Cohorts.live (afterwards 7 startG defer choiceR)).card=1 from live_eq,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [familyMenu h]
  ring

theorem familyTotal (h : Family g3 r3 w) (u : ℕ) :
    total8 (afterwards 7 g3 defer r3) u (radiusPrice 0 {0} g3 r3) ≤
      w * (1343216174905402685216298061504902100:ℚ) / 2^180 := by
  have bound (v : Mask) :
      priceRow u 0 {0} g3 r3 v 0 * ((2^180:ℕ):ℚ) ≤ ((w*ticks (indexOf v):ℕ):ℚ) := by
    have p := tickPay u (indexOf v) (indexLow v)
    rw [rebuild] at p
    rw [familyPrice h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left p (by positivity)
  have t := Sparse.totalPair (d:=0) (m:={0}) (r:=r3) u h.domain (by decide) (by decide)
    (by rw [h.muted];decide) (scale:=2^180) (by positivity) (fun v => w*ticks (indexOf v))
    h.shared.le bound
  rw [←mul_sum,tickTotal,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at t
  exact t

#print axioms familyTotal

end LatePair
end Duty
end

section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

open Pilot PairMenu
theorem partitionFacts {N : Type} [DecidableEq N] {fee : N → ℚ} {age : N → ℕ}
    {S : Finset N} {cs : List Assignment.Block} (h : Assignment.Partition fee age S cs) :
    occupancy cs = S.card ∧ ages cs = ∑ i ∈ S,age i ∧
    PairMenu.factor cs = ∏ i ∈ S, fee i := by
  induction h with
  | empty => simp [occupancy,ages,PairMenu.factor]
  | @step X Y a b cs d aa bb _ ih =>
    have x : ∑ i ∈ X,age i = X.card*b := by
      rw [sum_congr rfl bb,sum_const,smul_eq_mul]
    have y : ∏ i ∈ X,fee i = a^X.card := by
      rw [prod_congr rfl aa,prod_const]
    rw [card_union_of_disjoint d,sum_union d,prod_union d,x,y,←ih.1,←ih.2.1,←ih.2.2]
    simp [occupancy,ages,PairMenu.factor]

theorem classifyAll (g t : Fin 3 → Status) (S : Finset (Fin 3)) :
    occupancy (blockList 0 g t S) = S.card ∧
    ages (blockList 0 g t S) = ∑ i : ↥S, ageAt (t i.val) ∧
    PairMenu.factor (blockList 0 g t S) = ∏ i : ↥S, (unitsAt 0 (g i.val):ℚ) / 2048 := by
  have cover (i : ↥S) (_ : i ∈ (univ : Finset (↥S))) :
      ((unitsAt 0 (g i.val):ℚ) / 2048, ageAt (t i.val)) ∈ keys := by
    have a : unitsAt 0 (g i.val) ∈ [1,2,4,8] := by
      cases g i.val <;> simp only [unitsAt] <;> (try split_ifs) <;> decide
    have z : ageAt (t i.val) ∈ [0,1] := by
      unfold ageAt
      split <;> first | decide | split <;> decide
    have ok : ∀ x ∈ [1,2,4,8],∀ y ∈ [0,1],((x:ℕ)/ (2048:ℚ),y) ∈ keys := by
      intro x hx y hy
      simp at hx hy
      rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl <;> decide +kernel
    exact ok _ a _ z
  have h := partitionFacts (classify (fun i : ↥S => (unitsAt 0 (g i.val):ℚ)/2048)
    (fun i => ageAt (t i.val)) univ keys (by decide +kernel) cover)
  simpa only [card_univ,Fintype.card_coe,blockList] using h

variable {g3 : Fin 3 → Status} {r3 : Fin 3 → Choice}
local notation "U" => afterwards 7 g3 defer r3
local notation "S3" => (univ \ Cohorts.live U)

def weight3 (g3 : Fin 3 → Status) (r3 : Fin 3 → Choice) :=
  ∏ i : ↥(univ \ Cohorts.live (afterwards 7 g3 defer r3)), unitsAt 0 (g3 i.val)

theorem allFamilies (dom : Paired.History2754Arrival.domain 7 g3)
    (live : (Cohorts.live U).card = 1) (muted : (mutedSet r3).card = 0)
    (shared : base3 g3 r3 .shared = 2) : Family g3 r3 (weight3 g3 r3) := by
  have cnt : (S3).card=2 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,live]
  have two : base3 g3 r3 .count=2 := (count_eq _ _).trans cnt
  have c : sharedSet r3 S3 = S3 := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    rw [cnt,←shared_stat (r:=r3) (g:=g3) (d:=0) U S3]
    exact shared.ge
  have eq : (head3 r3 (base3 g3 r3) 0).ctx.blocks = blockList 0 g3 U S3 := by
    unfold head3 base3
    rw [←cell_eq]
    change blockList 0 g3 U (sharedSet r3 S3) = _
    rw [c]
  obtain ⟨a,b,f⟩ := classifyAll g3 U S3
  refine ⟨dom,live,muted,two,shared,?_,?_,?_⟩
  · rw [eq,b]
    exact age_stat _ _
  · rw [eq,a,cnt]
  rw [eq,f,prod_div_distrib,prod_const,card_univ,Fintype.card_coe,cnt]
  unfold weight3
  rw [Nat.cast_prod]
  ring

theorem unmutedTotal (u : ℕ) (dom : Paired.History2754Arrival.domain 7 g3)
    (live : 1 ≤ (Cohorts.live U).card) (muted : (mutedSet r3).card = 0) :
    total8 U u (radiusPrice 0 {0} g3 r3) ≤
      weight3 g3 r3 * (1343216174905402685216298061504902100:ℚ) / 2^180 := by
  have sub : base3 g3 r3 .shared ≤ 3-(Cohorts.live U).card := by
    unfold base3
    rw [shared_stat]
    have h : (sharedSet r3 S3).card ≤ (S3).card := card_le_card (filter_subset _ _)
    rwa [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at h
  by_cases small : base3 g3 r3 .shared ≤ 1
  · rw [Sparse.totalEmpty u dom (by decide) (by decide) (by rw [muted];decide) small]
    positivity
  exact familyTotal (allFamilies dom (by omega) muted (by omega)) u

#print axioms unmutedTotal

end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

def extraClear (q : ℕ) (i : Fin 4) (b : ℕ) :=
  empty (levelsAt 0) (rule q (4+i.val)) 521 510
    (Wide.demand q (Ordinary2754.cap q) 28 i 8 - q*(2^(i.val+1)-2)-b*2^(i.val+1)) 0

theorem allExtra : ([3,4,5,6,7,8,9,10].all fun q =>
    ([1,2,3].all fun i : Fin 4 => (List.range 5).all (extraClear q i))) = true := by
  decide +kernel

theorem extraHeights (i : Fin 4) :
    heights 8 (History2754.catalogue i 8) = levelsAt 0 := by
  fin_cases i <;> decide +kernel

theorem firstExtra (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (i : Fin 4) (hi : 0 < i.val) :
    empty (heights 8 (History2754.catalogue i 8)) (rule n (4+i.val)) 521
      (Draws.ceiling 8 (History2754.catalogue i 8))
      (laterDue n (Ordinary2754.cap n) i r) 0 = true := by
  have a := List.all_eq_true.mp allExtra n (by simp;omega)
  have b := List.all_eq_true.mp a i (by fin_cases i <;> first | decide | simp at hi)
  have c := List.all_eq_true.mp b (mutedSet r).card (List.mem_range.mpr (by omega))
  unfold Draws.ceiling laterDue
  rw [extraHeights,Fintype.card_fin,show (levelsAt 0).sup id=510 by decide +kernel]
  exact c

def charges (r : Fin n → Choice) := fun i => laterDue n (Ordinary2754.cap n) i r
def requestsAt (m : Mask) (d : Fin 4) := earlySlots m d [0,1,2,3]

theorem firstExtraZero (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (more : requestsAt m d ≠ []) (G : Cards → ℚ) (off : ∀ l : Cards, 0<l.length → G l=0) :
    stackList (fun _ => 8) (charges r) (program n d).early 521 (requestsAt m d) G = 0 := by
  cases e : requestsAt m d with
  | nil => contradiction
  | cons i ds =>
    have m0 : i ∈ requestsAt m d := by rw [e];simp
    have late : d.val < i.val := (mem_filter.mp (of_decide_eq_true (List.mem_filter.mp m0).2)).2
    rw [stackList]
    apply skip (firstExtra h k hm i (by omega))
    intro l hl
    have z : (fun a => G (l++a)) = fun _ => 0 := by
      funext a
      apply off
      simp;omega
    rw [z,Sparse.stackZero]

#print axioms firstExtraZero

theorem freeMask (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (more : requestsAt m d ≠ []) (c : Context) (lim : ℕ) (v : Mask)
    (bound : c.common ≤ 2) (shift : Bool) (ns : List ℕ)
    (cost : 1 < ns.length + (if shift then 1 else 0)) :
    PackedRow.oneMask c n (Ordinary2754.cap n) lim (charges r) d m v (program n d) shift ns = 0 := by
  unfold PackedRow.oneMask
  apply firstExtraZero h k hm more
  intro a ha
  have big : c.common < (input d shift ns a).length := by
    cases shift <;> simp [input] at * <;> omega
  have z (l : Cards) : PackedRow.finalPrice c d shift ns a l = 0 := by
    unfold PackedRow.finalPrice listPrice
    dsimp only
    split
    · unfold ChainRim.evaluate
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg (fun e => Nat.not_le_of_lt big e.1)
    rfl
  simp only [z,Sparse.fineZero]

theorem freeRun (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (more : requestsAt m d ≠ []) (c : Context) (lim : ℕ) (v : Mask)
    (bound : c.common ≤ 2) :
    PackedRow.run c n lim (∑ i,withheld d (r i)) (charges r) d m v (program n d) = 0 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (Sparse.smallPass h k r hm d)
  unfold PackedRow.run
  dsimp only
  rw [Sparse.skip a (fun ns hn => freeMask h k hm more c lim v bound false ns (by simpa using hn)),
      Sparse.skip b (fun ns hn => freeMask h k hm more c lim v bound true ns (by simp;omega)),add_zero]

#print axioms freeRun

theorem spareTotal (u : ℕ) (dom : Paired.History2754Arrival.domain 7 g)
    (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (more : requestsAt m d ≠ [])
    (pair : stats d g r T (univ \ Cohorts.live T) .shared ≤ 2) :
    total8 T u (radiusPrice d m g r) = 0 := by
  have off (v : Mask) (j : ℕ) : menuPrice d m g r v 0 j = 0 := by
    let base := stats d g r T (univ \ Cohorts.live T)
    let c := adjust (radiusAt r) (dataCell d r base j)
    have eq : menuPrice d m g r v 0 j = max 0 (c.bill n d m v (program n d)) := by
      simp only [menuPrice,c,base,Prod.snd_zero,tsub_zero]
    rw [eq,Cell.bill]
    exact (congrArg (max (0:ℚ)) (freeRun h k hm more c.ctx c.limit v pair)).trans (max_self _)
  have one (v : Mask) : priceRow u d m g r v 0 * ((1:ℕ):ℚ) ≤ ((0:ℕ):ℚ) := by
    rw [reachedDot _ _ dom (Pilot.emptyReached _ _) (by exact Nat.zero_lt_succ 25)]
    simp [off]
  have bound := Sparse.totalPair (d:=d) (m:=m) u dom h k hm (scale:=1) (by decide) (fun _ => 0) pair one
  simp only [sum_const_zero,Nat.cast_zero,zero_div] at bound
  exact le_antisymm bound (total8Nonneg _ _)

#print axioms spareTotal

end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

variable {g3 : Fin 3 → Status} {r3 : Fin 3 → Choice}
local notation "U" => afterwards 7 g3 defer r3

theorem moreAtZero {incoming first : Bool} (h : m ∈ Paired.Duty.selected 0 incoming first)
    (ne : m ≠ {0}) : requestsAt m 0 ≠ [] := by
  intro e
  have hz : (0:Fin 4) ∈ m := (mem_filter.mp (mem_filter.mp h).1).2
  apply ne
  apply Subset.antisymm
  · intro i hi
    apply mem_singleton.mpr
    by_contra diff
    have hm : i ∈ requestsAt m 0 := by
      refine List.mem_filter.mpr ⟨by fin_cases i <;> decide,decide_eq_true ?_⟩
      refine mem_filter.mpr ⟨hi,?_⟩
      change 0 < i.val
      exact Nat.pos_of_ne_zero (fun z => diff (Fin.ext z))
    simp [e] at hm
  exact singleton_subset_iff.mpr hz

def dateZero (g : Fin 3 → Status) (r : Fin 3 → Choice) (m : Mask) :=
  if m={0} then weight3 g r * (1343216174905402685216298061504902100:ℚ) / 2^180 else 0

theorem selectedTotal (u : ℕ) (dom : Paired.History2754Arrival.domain 7 g3)
    (live : 1 ≤ (Cohorts.live U).card) (muted : (mutedSet r3).card = 0)
    {incoming first : Bool} (h : m ∈ Paired.Duty.selected 0 incoming first) :
    total8 U u (radiusPrice 0 m g3 r3) ≤ dateZero g3 r3 m := by
  unfold dateZero
  split
  · rename_i e
    subst m
    exact unmutedTotal u dom live muted
  rename_i ne
  have pair : stats 0 g3 r3 U (univ \ Cohorts.live U) .shared ≤ 2 := by
    rw [shared_stat]
    refine le_trans (card_le_card (filter_subset _ _)) ?_
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  exact (spareTotal u dom (by decide) (by decide) (by rw [muted];decide)
    (moreAtZero h ne) pair).le

#print axioms selectedTotal

end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

variable {p : Paired.Pick (Fin n)} {incoming first : Bool}
def freeLabels (g : Fin n → Status) (p : Paired.Pick (Fin n)) :=
  univ.filter fun i => p i = none ∧ (g i).live ≠ true

theorem freeCap {l : Mask} {u : ℕ} {f : Fin 4 → Bool}
    {a : Paired.Labeling l (Fin n)} (y : Paired.Choices g u 7 f (Paired.role a))
    (hp : p = pickBand g (Paired.picked y)) (S : Finset (Fin n)) :
    (sharedSet (Paired.picked y) S).card ≤ (freeLabels g p).card := by
  apply card_le_card
  intro j hj
  have off := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · simp [hp,pickBand,Paired.band,off,Choice.shape]
  intro on
  have mem : Paired.picked y j ∈ Paired.offers (g j) u 7 f (Paired.role a j) :=
    List.get_mem _ _
  rw [off] at mem
  cases e : Paired.role a j <;> simp [e,Paired.offers,Paired.menu,on,rootRuns] at mem

theorem muteCap {l : Mask} {u : ℕ} {f : Fin 4 → Bool}
    {a : Paired.Labeling l (Fin n)} (y : Paired.Choices g u 7 f (Paired.role a)) :
    (mutedSet (Paired.picked y)).card ≤ l.card*2 := by
  have sub : mutedSet (Paired.picked y) ⊆ univ.image a := by
    intro j hj
    by_contra ne
    have no : ¬∃ b,a b = j := fun ⟨b,hb⟩ => ne (mem_image.mpr ⟨b,mem_univ _,hb⟩)
    have eq : Paired.role a j = none := by simp [Paired.role,no]
    have mem : Paired.picked y j ∈ Paired.offers (g j) u 7 f (Paired.role a j) :=
      List.get_mem _ _
    rw [eq,Paired.offers] at mem
    obtain ⟨z,_,hz⟩ := List.mem_map.mp mem
    have h := (mem_filter.mp hj).2
    rw [←hz] at h
    exact h rfl
  refine le_trans (card_le_card sub) (le_trans card_image_le ?_)
  simp

theorem vacantChecks (dom : Paired.History2754Arrival.domain 7 g) (h : 3 ≤ n) (k : n ≤ 10)
    (cap : ∀ m ∈ Paired.Duty.selected d incoming first,
      (n ≤ 4 ∨ (Partial.due incoming d m).card ≤ 2) ∧
      ((freeLabels g p).card ≤ 1 ∨ ((freeLabels g p).card ≤ 2 ∧ requestsAt m d ≠ []))) :
    RadiusChecks i d g p incoming first (fun _ _ _ => 0) := by
  intro m hm
  refine ⟨fun _ _ => le_rfl,?_⟩
  intro x l a y eq _
  have muted : (mutedSet (Paired.picked y)).card ≤ 4 := by
    rcases (cap m hm).1 with low|low
    · exact le_trans (by simpa using card_le_univ (mutedSet (Paired.picked y))) low
    have t := muteCap y
    change l.card ≤ 2 at low
    omega
  have b (S : Finset (Fin n)) (t : Fin n → Status) : stats d g (Paired.picked y) t S .shared ≤
      (freeLabels g p).card := by rw [shared_stat];exact freeCap y eq _
  rcases (cap m hm).2 with low|⟨low,more⟩
  · exact (Sparse.totalEmpty (d:=d) (m:=m) (Event.width i) dom h k muted
      (le_trans (b _ _) low)).le
  exact (spareTotal (Event.width i) dom h k muted more (le_trans (b _ _) low)).le

#print axioms vacantChecks

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
