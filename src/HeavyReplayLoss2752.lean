import HeavyFunding2752
import HeavyRankCap2752
import Uniform2754LatePrefixSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def pt (r : Row) (t d : ℕ) : ℚ := (point r.width t d false : ℚ) / 2^48

def directRate (r : Row) (t : ℕ) := pt r t 2049 + 3 * pt r t 1024 / 2
def pairRate (r : Row) (t : ℕ) := 5 * pt r (t+1) 1024 * pt r (t+1) 1023
def perSlot (r : Row) (t : ℕ) := directRate r t + ((r.lanes-1 : ℕ) : ℚ) * pairRate r t
def growth (r : Row) (t : ℕ) : ℚ :=
  if t = r.last then 1 else 1 + r.lanes * perSlot r t

theorem perSlot_nn (r : Row) (t : ℕ) : 0 ≤ perSlot r t := by
  unfold perSlot directRate pairRate pt
  positivity

theorem growth_nn (r : Row) (t : ℕ) : 0 ≤ growth r t := by
  unfold growth
  have := perSlot_nn r t
  split <;> positivity

theorem point_max (u t d : ℕ) (b : Bool) :
    point u t d b ≤ point u t d false := by
  cases b
  · exact le_rfl
  · exact point_mono _ _ _ _

theorem total_cap (r : Row) (s : State) (t : ℕ) (a : Bool) (date d m : ℕ) :
    s.total r t a date d m ≤ m * point r.width date d false := by
  unfold State.total
  dsimp only
  split
  · exact Nat.mul_le_mul_left _ (point_max _ _ _ _)
  · next no =>
      let z := if s.group = 7 then r.lanes else 2*s.group
      have le : z ≤ m := by
        by_contra! big
        apply no
        have small : m ≤ (if s.group = 7 then r.lanes else 2*s.group) := big.le
        simp [small]
      refine (Nat.add_le_add (Nat.mul_le_mul_left z (point_max _ _ _ _))
        (Nat.mul_le_mul_left (m-z) (point_mono _ _ _ false))).trans_eq ?_
      rw [← Nat.add_mul,Nat.add_sub_of_le le]

theorem total_rate (r : Row) (s : State) (t : ℕ) (a : Bool) (date d m : ℕ) :
    (s.total r t a date d m : ℚ) / 2^48 ≤ m * pt r date d := by
  rw [pt,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast total_cap r s t a date d m) (by positivity)

theorem slot_sum {r : Row} {s : State} (h : Counts r s) :
    s.slots r false + s.slots r true ≤ r.lanes := by
  have hn := h.count
  simp [State.slots] <;> omega

theorem slot_rest {r : Row} {s : State} (h : Counts r s) (a : Bool)
    (ha : s.slots r a ≠ 0) :
    (s.slots r false - (a == false).toNat) + (s.slots r true - (a == true).toNat)
      ≤ r.lanes - 1 := by
  have hn := slot_sum h
  cases a <;> simp <;> omega

def gross (v : Move) : ℚ :=
  (v.weight : ℚ) / 2^v.shift * (if v.pending then 5 else 1)

def grossList (l : List Move) := (l.map gross).sum

theorem gross_append (a b : List Move) :
    grossList (a ++ b) = grossList a + grossList b := by simp [grossList]

theorem gross_upper (r : Row) (t : ℕ) (s : State) (d : Transition) :
    stepValue rankPrice r t s pendingWeight d ≤ gross d.2 := by
  unfold stepValue
  dsimp only
  exact mul_le_mul_of_nonneg_right (amount_cap _ _ _ _ _)
    (zero_le_one.trans (weight_one (target r t (s.reset r t) d.1 d.2)))

def singles (next w d near far : ℕ) (p rebate : Bool) :=
  [Move.mk next false 0 p .skip (w*(near+far)) (d+49) true,
   Move.mk next false 0 true .leave (w*far) (d+48+(rebate && !p).toNat) true,
   Move.mk (next+1) false 0 p .join (w*near) (d+49) true]

theorem singles_bound (next w d near far : ℕ) (p rebate : Bool) :
    grossList (singles next w d near far p rebate) ≤
      (w:ℚ) / 2^d * ((near:ℚ)/2^48 + 3*((far:ℚ)/2^48)/2) := by
  have small : ((w*far : ℕ) : ℚ) / 2^(d+48+(rebate && !p).toNat) ≤
      ((w*far : ℕ) : ℚ) / 2^(d+48) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  simp only [grossList,singles,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    gross,Bool.false_eq_true,if_false,mul_one,add_zero]
  refine (add_le_add le_rfl (add_le_add small le_rfl)).trans_eq ?_
  push_cast
  rw [pow_add,pow_add]
  ring

theorem pair_bound (next add w d inner outer : ℕ) (p : Bool) :
    gross (Move.mk next true add p .skip (w*inner*outer) (d+96) true) =
      (w:ℚ)/2^d * (5*((inner:ℚ)/2^48)*((outer:ℚ)/2^48)) := by
  simp only [gross,if_true,Nat.cast_mul,pow_add]
  ring

theorem direct_bound (r : Row) (t : ℕ) (s : State) (a : Bool) (next w d size : ℕ) :
    grossList (singles next w d (s.total r t a t 2049 size) (s.total r t a t 1024 size)
      s.pending (rebate r t s)) ≤ (w:ℚ)/2^d * (size * directRate r t) := by
  refine (singles_bound ..).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have x := total_rate r s t a t 2049 size
  have y := total_rate r s t a t 1024 size
  unfold directRate
  linarith

def restSlots (r : Row) (s : State) (a c : Bool) :=
  s.slots r c - (a == c).toNat

def pairPart (r : Row) (t : ℕ) (s : State) (a : Bool) (next w age : ℕ) (c : Bool) :=
  let m := restSlots r s a c
  if (c || age >= 8) && m > 0 then
    let u := s.total r t a (t+1) 1024 (s.slots r a)
    let v := s.total r t c (t+1) 1023 m
    [Move.mk next true (a.toNat+c.toNat) s.pending .skip (w*u*v) (s.center+2+96) true]
  else []

def factorAt (s : State) (w : ℕ) := (w:ℚ)/2^(s.center+2)

theorem pair_part_le (r : Row) (t : ℕ) (s : State) (a : Bool) (next w age : ℕ) (c : Bool) :
    grossList (pairPart r t s a next w age c) ≤
      factorAt s w * (s.slots r a * pairRate r t) * restSlots r s a c := by
  unfold pairPart
  dsimp only
  split
  · simp only [grossList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,pair_bound]
    have hu := total_rate r s t a (t+1) 1024 (s.slots r a)
    have hv := total_rate r s t c (t+1) 1023 (restSlots r s a c)
    have e := mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℚ) ≤ 5))
      hv (by positivity) (by unfold pt; positivity)
    refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (w:ℚ)/2^(s.center+2))).trans_eq ?_
    unfold factorAt pairRate
    ring
  · change (0:ℚ) ≤ _
    unfold factorAt pairRate pt
    positivity

theorem pair_slots {r : Row} {s : State} (h : Counts r s) (t : ℕ) (a : Bool)
    (ha : s.slots r a ≠ 0) (next w age : ℕ) :
    grossList ([false,true].flatMap (pairPart r t s a next w age)) ≤
      factorAt s w * (s.slots r a * pairRate r t) * ((r.lanes-1:ℕ):ℚ) := by
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,gross_append]
  refine (add_le_add (pair_part_le _ _ _ _ _ _ _ false)
    (pair_part_le _ _ _ _ _ _ _ true)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold factorAt pairRate pt; positivity)
  unfold restSlots
  exact_mod_cast slot_rest h a ha

theorem activate_le {r : Row} {s : State} (h : Counts r s) (t i next w : ℕ) (a : Bool) :
    grossList (activate r t s i next w a) ≤ factorAt s w * (s.slots r a * perSlot r t) := by
  have p := perSlot_nn r t
  unfold activate
  dsimp only
  split
  · change (0:ℚ) ≤ _
    unfold factorAt
    positivity
  rename_i ha
  rw [gross_append]
  let age := if t < r.start then t else t-r.start
  have d := direct_bound r t s a next w (s.center+2) (s.slots r a)
  have b := pair_slots h t a ha next w age
  refine le_trans (b:=factorAt s w * (s.slots r a * directRate r t) +
    factorAt s w * (s.slots r a * pairRate r t) * ((r.lanes-1:ℕ):ℚ)) (add_le_add ?_ ?_) ?_
  · split
    · exact d
    · change (0:ℚ) ≤ _
      unfold factorAt directRate pt
      positivity
  · split
    · exact b
    · change (0:ℚ) ≤ _
      unfold factorAt pairRate pt
      positivity
  · unfold perSlot
    exact le_of_eq (by ring)

def modeFactor (r : Row) (t : ℕ) (s : State) (mode : ℕ) :=
  if s.pending then
    if s.pending && mode == 0 then (if rebate r t s then 3 else 12)
    else (if rebate r t s then 1 else 3)
  else 4

def idleMoves (r : Row) (t : ℕ) (s : State) (i w mode : ℕ) : List Move :=
  let serves := s.pending && mode == 0
  if t == r.last || serves || s.center != 0 then
    let test := if t == r.last || (!serves && i == s.center) then Check.old else Check.skip
    [Move.mk (i + (mode == 2).toNat) false 0 s.pending test w (s.center+2) false]
  else []

theorem idle_le (r : Row) (t : ℕ) (s : State) (i w mode : ℕ) :
    grossList (idleMoves r t s i w mode) ≤ factorAt s w := by
  unfold idleMoves
  dsimp only
  split
  · simp [grossList,gross,factorAt]
  · change (0:ℚ) ≤ _
    unfold factorAt
    positivity

theorem activate_both {r : Row} {s : State} (h : Counts r s) (t i next w : ℕ) :
    grossList ([false,true].flatMap (activate r t s i next w)) ≤
      factorAt s w * (r.lanes * perSlot r t) := by
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,gross_append]
  refine (add_le_add (activate_le h t i next w false) (activate_le h t i next w true)).trans ?_
  rw [← mul_add,← add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast slot_sum h) (perSlot_nn _ _)) (by unfold factorAt; positivity)

theorem moves_le {r : Row} {s : State} (h : Counts r s) (t i base mode : ℕ) :
    grossList (moves r t s i base mode) ≤
      factorAt s base * growth r t * modeFactor r t s mode := by
  let w := base * modeFactor r t s mode
  let next := i + (mode == 2).toNat
  have e : factorAt s base * growth r t * modeFactor r t s mode =
      factorAt s w * growth r t := by
    unfold factorAt w
    push_cast
    ring
  rw [e]
  change grossList (if t == r.last then idleMoves r t s i w mode else
    idleMoves r t s i w mode ++ [false,true].flatMap (activate r t s i next w)) ≤ _
  by_cases last : t = r.last
  · simp only [beq_iff_eq,last,growth,if_true,mul_one]
    exact idle_le _ _ _ _ _ _
  · simp only [beq_iff_eq,if_neg last,gross_append,growth,mul_add,mul_one]
    exact add_le_add (idle_le _ _ _ _ _ _) (activate_both h t i next w)

theorem mode_total (r : Row) (t : ℕ) (s : State) :
    ((List.range (if s.pending then 3 else 1)).map
      (fun i => (modeFactor r t s i : ℚ))).sum ≤ 4 * pendingWeight s := by
  cases p : s.pending <;> cases e : rebate r t s <;>
    norm_num [modeFactor,pendingWeight,p,e,List.range_succ]

def grossSum (l : List Transition) := (l.map fun d => gross d.2).sum

theorem flat_bound {I : Type} (xs : List I) (f : I → List Transition) (w : I → ℚ) (c : ℚ)
    (h : ∀ i, grossSum (f i) ≤ c * w i) :
    grossSum (xs.flatMap f) ≤ c * (xs.map w).sum := by
  induction xs with
  | nil => simp [grossSum]
  | cons i xs ih =>
    have plus (a b : List Transition) : grossSum (a ++ b) = grossSum a + grossSum b := by
      simp [grossSum]
    rw [List.flatMap_cons,plus,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (h i) ih

theorem split_count (xs : List ℕ) : (splitMarks xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [splitMarks,List.length_cons,pow_succ,← ih]
    generalize splitMarks xs = l
    induction l with
    | nil => rfl
    | cons m l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp [Nat.add_mul,Nat.add_comm]

theorem thin_count (xs : List ℕ) :
    ((splitMarks xs).map (fun _ => (1:ℚ))).sum = 2^xs.length := by
  rw [← Nat.cast_ofNat (R:=ℚ) (n:=2),← Nat.cast_pow,← split_count]
  induction splitMarks xs with
  | nil => simp
  | cons a l ih => simp [ih,add_comm]

theorem anon_count (n : ℕ) :
    ((List.range (n+1)).map fun a => (choose n a : ℚ)).sum = 2^n := by
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [choose_eq]
  exact_mod_cast Nat.sum_range_choose n

def modeList (r : Row) (t : ℕ) (s : State) (m : Marks) (i base : ℕ) :=
  (List.range (if s.pending then 3 else 1)).flatMap fun mode =>
    (moves r t s i base mode).map (fun v => (m,v))

theorem modes_le {r : Row} {s : State} (h : Counts r s) (t : ℕ) (m : Marks) (i base : ℕ) :
    grossSum (modeList r t s m i base) ≤
      factorAt s base * growth r t * (4 * pendingWeight s) := by
  unfold modeList
  refine (flat_bound _ _ (fun mode => (modeFactor r t s mode : ℚ))
    (factorAt s base * growth r t) ?_).trans ?_
  · intro mode
    simpa only [grossSum,List.map_map,Function.comp_def,grossList] using
      moves_le h t i base mode
  · exact mul_le_mul_of_nonneg_left (mode_total r t s)
      (mul_nonneg (by unfold factorAt; positivity) (growth_nn _ _))

def oneSplit (r : Row) (t : ℕ) (s : State) (split : Marks) :=
  let anon := s.center - s.marks.active.length
  let m := {split with retired := split.retired ++ s.marks.retired}
  (List.range (anon+1)).flatMap fun a =>
    let i := a + m.active.length
    if t == r.last && i != s.center then [] else modeList r t s m i (choose anon a)

def commonPrice (r : Row) (t : ℕ) (s : State) :=
  factorAt s 1 * growth r t * (4 * pendingWeight s)

theorem one_split_le {r : Row} {s : State} (h : Counts r s) (t : ℕ) (m : Marks) :
    grossSum (oneSplit r t s m) ≤
      commonPrice r t s * 2^(s.center - s.marks.active.length) := by
  rw [← anon_count]
  unfold oneSplit
  apply flat_bound
  intro a
  dsimp only
  split
  · change (0:ℚ) ≤ _
    have hg := growth_nn r t
    have hw : 0 ≤ pendingWeight s := zero_le_one.trans (weight_one s)
    unfold commonPrice factorAt
    positivity
  · refine (modes_le h t _ _ _).trans_eq ?_
    unfold commonPrice factorAt
    rw [Nat.cast_one]
    ring

theorem column_le {r : Row} {s : State} (h : Counts r s) (t : ℕ) :
    grossSum ((splitMarks s.marks.active).flatMap (oneSplit r t s)) ≤
      growth r t * pendingWeight s := by
  let b := commonPrice r t s * 2^(s.center - s.marks.active.length)
  refine (flat_bound _ _ (fun _ => 1) b (fun m => ?_)).trans_eq ?_
  · rw [mul_one]
    exact one_split_le h t m
  · rw [thin_count]
    unfold b
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel h.active]
    unfold commonPrice factorAt
    rw [Nat.cast_one,pow_add]
    field_simp
    <;> ring

theorem step_growth (r : Row) : GrowthOK r (growth r) := by
  intro t _ s h
  have bound : step rankPrice r t pendingWeight s ≤ grossSum (expand r t s) := by
    unfold step grossSum
    apply List.sum_le_sum
    intro d _
    exact gross_upper _ _ _ _
  refine bound.trans ((column_le (h.reset t) t).trans_eq ?_)
  unfold State.reset
  split <;> rfl

def roundingAllowance (n : ℕ) : ℕ :=
  (n+1)^3 * 256 * Nat.choose 23 9 * 512 * 33 * 5

def replayLoss (r : Row) (cut : ℕ) : ℕ → ℚ
  | 0 => 0
  | t+1 =>
    let x := replayLoss r cut t + dropMass r cut t
    if x = 0 then 0 else (⌈growth r t * x⌉ : ℤ) + (roundingAllowance r.lanes : ℚ)

theorem replay_pay (r : Row) (cut t : ℕ) :
    growth r t * (replayLoss r cut t + dropMass r cut t) ≤ replayLoss r cut (t+1) := by
  rw [replayLoss]
  dsimp only
  split
  · next h => rw [h,mul_zero]
  · exact (Int.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

def reverseCap (r : Row) : ℕ → ℚ
  | 0 => 2
  | u+1 => reverseCap r u * growth r (r.last-u)

theorem reverse_nn (r : Row) (u : ℕ) : 0 ≤ reverseCap r u := by
  induction u with
  | zero => norm_num [reverseCap]
  | succ u ih => exact mul_nonneg ih (growth_nn _ _)

def replayBudget (r : Row) (cut : ℕ) : Budget r cut where
  growth := growth r
  B t := reverseCap r (r.last+1-t)
  Z := replayLoss r cut
  zero := rfl
  finish := by rw [Nat.sub_self,reverseCap]
  nn t _ := reverse_nn _ _
  back t ht := by
    rw [show r.last+1-t = r.last-t+1 by omega,reverseCap,
      show r.last-(r.last-t)=t by omega,Nat.add_sub_add_right]
  pay t _ := replay_pay _ _ _

theorem replay_loss (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (cut : ℕ) :
    let r := rowFor k n j
    let Y := paidCell (n:=n) r cut
    (∑ z : Cell n, (max (Y z) (2^256 * mass k hn hj z.val) - Y z)) ≤
      2 * replayLoss r cut (j+1) :=
  dual_loss k hn hj lo (replayBudget (rowFor k n j) cut)
    (funded_of_growth _ (step_growth _))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
