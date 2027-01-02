import Uniform2754OrdinaryHistoryProbeMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
structure Factors where
  block : (i : Fin 11) → Site → Bits 4 → Fin (radix i.val) → ℚ
  last : Site → PhysicalRanks.Column → ℚ

namespace Factors
variable (F : Factors) (k : Fin 3)
def factorsAt (c : Core k) (u : Vector11) (z : PhysicalRanks.Column) :=
  (∏ i,F.block i ((routeOf k c).site (4*i.val)) (letter k i c) (u i)) *
    F.last ((routeOf k c).site 44) z
def amount (a : Ticket) :=
  factorsAt F k (draw k a).1 (draw k a).2.1 (draw k a).2.2.1
def meanBlock (i : Fin 11) (x : Site) (v : Bits 4) := avg (F.block i x v)
def finalSite (x : Site) := avg (F.last x)
def band (c : Core k) (i : Fin 11) :=
  F.meanBlock i ((routeOf k c).site (4*i.val)) (letter k i c)
def factorCore :=
  avg fun c : Core k => (∏ b,F.band k c b)*F.finalSite ((routeOf k c).site 44)
theorem factorMean : avg (F.amount k) = F.factorCore k := by
  rw [avgCongr (draw k),avgProd]
  apply congrArg avg
  funext c
  rw [avgProd]
  simp only [amount,Equiv.apply_symm_apply,factorsAt]
  simp_rw [avgProd (A:=PhysicalRanks.Column) (B:=Event.Other k)]
  simp_rw [avgConst,avgTimes]
  rw [←show avg (fun u : Vector11 => ∏ i,F.block i ((routeOf k c).site (4*i.val))
      (letter k i c) (u i)) = ∏ b,F.band k c b by
    unfold band meanBlock avg
    rw [prod_div_distrib,Fintype.prod_sum (fun b z =>
      F.block b ((routeOf k c).site (4*b.val)) (letter k b c) z)]
    simp only [Vector11,Fintype.card_pi,Nat.cast_prod]]
  conv => rhs;rw [mul_comm,←avgTimes]
  apply congrArg avg
  funext u
  exact mul_comm _ _
theorem older (i : Fin 11) (c : Core k) (v : Bits 4) {a : Fin 11} (ha : a.val < i.val) :
    F.band k (redraw k i c v) a = F.band k c a := by
  unfold band
  rw [redrawPos _ _ _ _ _ (by omega)]
  have e : letter k a (redraw k i c v) = letter k a c := by
    funext d
    rw [←letterDir,←letterDir,redrawPast _ _ _ _ _ (by omega)]
  rw [e]

def via (i : Fin 11) (G : Site → ℚ) (x : Site) :=
  avg fun v : Bits 4 => F.meanBlock i x v * G (through x v 4)

#print axioms factorMean
end Factors
end

section
namespace Factors
variable (F : Factors) (k : Fin 3)
def pastWords (n : ℕ) (c : Core k) :=
  ∏ b ∈ beforeWords n,F.band k c b

def partialCost (n : ℕ) (G : Site → ℚ) :=
  avg fun c : Core k => F.pastWords k n c * G ((routeOf k c).site (4*n))

theorem peel (i : Fin 11) (G : Site → ℚ) :
    F.partialCost k (i.val+1) G = F.partialCost k i.val (F.via i G) := by
  unfold partialCost
  rw [refresh k i]
  apply congrArg avg
  funext c
  rw [via,←avgTimes]
  apply congrArg avg
  funext v
  have e : beforeWords (i.val+1) = insert i (beforeWords i.val) := by
    ext a
    simp only [beforeWords,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  have h : F.pastWords k i.val (redraw k i c v) = F.pastWords k i.val c :=
    prod_congr rfl (fun a ha => F.older k i c v (mem_filter.mp ha).2)
  have g : F.pastWords k (i.val+1) (redraw k i c v) =
      F.band k (redraw k i c v) i * F.pastWords k i.val c := by
    rw [←h,pastWords,pastWords,e,prod_insert (by simp [beforeWords])]
  rw [g,band,show 4*(i.val+1)=4*i.val+4 by omega,throughEq k i _ 4 le_rfl,
    recover,redrawPos _ _ _ _ _ le_rfl]
  ring

def tableStep : ℕ → Site → ℚ
  | 0 => F.finalSite
  | n+1 => F.via ⟨10-n,by omega⟩ (tableStep n)

theorem backwards (n : ℕ) (hn : n ≤ 11) :
    F.partialCost k (11-n) (F.tableStep n) = F.factorCore k := by
  induction n with
  | zero =>
    have h : beforeWords 11 = univ := by ext a;simp [beforeWords]
    simp only [partialCost,pastWords,Nat.sub_zero,h,tableStep,factorCore]
  | succ n ih =>
    rw [tableStep,show 11-(n+1)=10-n by omega,←peel F k ⟨10-n,by omega⟩]
    have e : (⟨10-n,by omega⟩:Fin 11).val+1=11-n := by dsimp;omega
    rw [e]
    exact ih (by omega)

theorem dpPrice : F.factorCore k =
    avg (fun x => F.tableStep 11 (startVertex k x)) := by
  rw [←backwards F k 11 le_rfl,partialCost,avgProd]
  apply congrArg avg
  funext x
  change avg (fun y : Bits 44 => F.pastWords k 0 (x,y) * F.tableStep 11 (startVertex k x)) = _
  simp [pastWords,beforeWords,avgConst]

#print axioms peel
#print axioms dpPrice
end Factors
end

section
section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

structure MomentRule (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool) where
  U : Finset Probe
  W : Probe → ℚ
  F : Factors
  legal : ∀ q ∈ U,selected j b q
  unit : ∀ q ∈ U,1 ≤ W q
  localPay : ∀ a,rewarded k j r b W U a ≤ F.amount k a

variable {k : Fin 3} {j : ℕ} {r : Ticket} {b : Bool} (R : MomentRule k j r b)

def MomentRule.price (n : ℕ) :=
  (avg (fun x => R.F.tableStep 11 (startVertex k x)))^n / ∏ q ∈ R.U,R.W q

theorem MomentRule.pay (n : ℕ) :
    probeSweep k j r b n R.U ≤ R.price n := by
  have lower : 1 ≤ ∏ q ∈ R.U,R.W q := one_le_prod R.unit
  have pos : 0 < ∏ q ∈ R.U,R.W q := lt_of_lt_of_le zero_lt_one lower
  rw [MomentRule.price,le_div_iff₀ pos,mul_comm,←Factors.dpPrice,←Factors.factorMean]
  have h := compareMoment k j r b R.W R.U R.unit n ∅ R.U (Subset.refl _)
  rw [empty_union,weightedEmpty] at h
  apply h.trans
  refine pow_le_pow_left₀ ?_ (avgMono R.localPay) n
  unfold avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro a _
  unfold rewarded
  split
  · exact le_rfl
  apply prod_nonneg
  intro q hq
  split
  · exact zero_le_one.trans (R.unit q hq)
  exact zero_le_one

theorem momentUpper (S : ∀ b,MomentRule k j r b) (hj : j<44) (n : ℕ) :
    probeOrdinary k j r n ≤ ∑ b,(S b).price n := by
  let s : Screen j := ⟨fun b => (S b).U,fun b => (S b).legal⟩
  have h := Ledger.sound k j r (screened k j r s) n
  rw [screenStart k j r s n hj] at h
  exact h.trans (sum_le_sum (fun b _ => (S b).pay n))
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ)

def noHits (a : Ticket) (T : Finset Probe) := ∀ q ∈ T,¬probe k j r a q
def paidAverage (T : Finset Probe) := avg fun a => G a * Masks.ind (noHits k j r a T)
def paidTerm (n : ℕ) (T : Finset Probe) := (-1:ℚ)^T.card*(paidAverage k j r G T)^n

theorem paidStep (U : Finset Probe) (a : Ticket) (c : Finset Probe → ℚ) :
    G a * (∑ T ∈ (U.filter fun q => ¬probe k j r a q).powerset,c T) =
    ∑ T ∈ U.powerset,c T * (G a * Masks.ind (noHits k j r a T)) := by
  have s : (U.filter fun q => ¬probe k j r a q).powerset =
      U.powerset.filter (fun T => noHits k j r a T) := by
    ext T
    rw [mem_filter,mem_powerset,mem_powerset,noHits]
    constructor
    · intro h
      exact ⟨fun q hq => (mem_filter.mp (h hq)).1,fun q hq => (mem_filter.mp (h hq)).2⟩
    rintro ⟨t,h⟩ q hq
    exact mem_filter.mpr ⟨t hq,h q hq⟩
  rw [s,sum_filter,mul_sum]
  apply sum_congr rfl
  intro T _
  rw [Masks.ind]
  split <;> ring

theorem weightedSigned (n : ℕ) (U : Finset Probe) :
    weightedSweep k j r G n U = ∑ T ∈ U.powerset,paidTerm k j r G n T := by
  induction n generalizing U with
  | zero =>
    have e : (∏ _ ∈ U,(1+(-1:ℚ))) = ∑ T ∈ U.powerset,∏ _ ∈ T,(-1:ℚ) := prod_one_add U
    simp only [prod_const] at e
    simp only [weightedSweep,paidTerm,pow_zero,mul_one,←e]
    by_cases h : U=∅
    · simp [Masks.ind,h]
    simp [Masks.ind,h,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]
  | succ n ih =>
    rw [weightedSweep]
    simp_rw [ih,paidStep k j r G U _ (paidTerm k j r G n)]
    unfold avg
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun T _ => ?_
    rw [←mul_sum,mul_div_assoc]
    change paidTerm k j r G n T * paidAverage k j r G T = _
    rw [paidTerm,paidTerm,pow_succ _ n,mul_assoc]
end

section
section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (k : Fin 3) (j : ℕ) (r : Ticket)
theorem weightedMono {G F : Ticket → ℚ} (h : ∀ a,0 ≤ G a ∧ G a ≤ F a) (n : ℕ) (T : Finset Probe) :
    0 ≤ weightedSweep k j r G n T ∧ weightedSweep k j r G n T ≤ weightedSweep k j r F n T := by
  induction n generalizing T with
  | zero =>
    rw [weightedSweep,weightedSweep]
    exact ⟨by unfold Masks.ind;split <;> norm_num,le_rfl⟩
  | succ n ih =>
    rw [weightedSweep,weightedSweep]
    constructor
    · unfold avg
      apply div_nonneg _ (by positivity)
      exact sum_nonneg fun a _ => mul_nonneg (h a).1 (ih _).1
    apply avgMono
    intro a
    exact mul_le_mul (h a).2 (ih _).2 (ih _).1 ((h a).1.trans (h a).2)

structure Hybrid (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool) extends MomentRule k j r b where
  T : Finset Probe
  specific : ∀ q ∈ T,selected j b q
  cost : Finset Probe → Factors
  exactFee : ∀ A ⊆ T,∀ a,F.amount k a * Masks.ind (noHits k j r a A) = (cost A).amount k a

variable {k : Fin 3} {j : ℕ} {r : Ticket} {b : Bool} (R : Hybrid k j r b)
def Hybrid.priceAll (n : ℕ) :=
  (∑ A ∈ R.T.powerset,(-1:ℚ)^A.card *
    (avg fun x => (R.cost A).tableStep 11 (startVertex k x))^n) / ∏ q ∈ R.U,R.W q

theorem Hybrid.row (n : ℕ) :
    probeSweep k j r b n (R.T ∪ R.U) ≤ R.priceAll n := by
  have lower : 1 ≤ ∏ q ∈ R.U,R.W q := one_le_prod R.unit
  rw [Hybrid.priceAll,le_div_iff₀ (lt_of_lt_of_le zero_lt_one lower),mul_comm]
  refine (compareMoment k j r b R.W R.U R.unit n R.T R.U (Subset.refl _)).trans ?_
  have h (a) : 0 ≤ rewarded k j r b R.W R.U a ∧ rewarded k j r b R.W R.U a ≤ R.F.amount k a := by
    refine ⟨?_,R.localPay _⟩
    unfold rewarded
    split
    · exact le_rfl
    exact prod_nonneg (fun q hq => by split;exact zero_le_one.trans (R.unit _ hq);exact zero_le_one)
  apply (weightedMono k j r h n R.T).2.trans_eq
  rw [weightedSigned]
  refine sum_congr rfl fun A hA => ?_
  rw [paidTerm,paidAverage,←Factors.dpPrice,←Factors.factorMean]
  simp_rw [R.exactFee A (mem_powerset.mp hA)]

theorem hybridUpper (S : ∀ b,Hybrid k j r b) (hj : j<44) (n : ℕ) :
    probeOrdinary k j r n ≤ ∑ b,(S b).priceAll n := by
  let s : Screen j := ⟨fun b => (S b).T ∪ (S b).U,
    fun b q h => (mem_union.mp h).elim ((S b).specific q) ((S b).legal q)⟩
  have h := Ledger.sound k j r (screened k j r s) n
  rw [screenStart k j r s n hj] at h
  exact h.trans (sum_le_sum (fun b _ => (S b).row n))
end

variable (k : Fin 3) (r : Ticket) (D : Finset Atom)
def slotSafe (i : Fin 11) (x : Site) (v : Bits 4) (z : Fin (radix i.val)) :=
  ∀ d : Fin 4, let t := 4*i.val+d.val
    safeTurn k r D t (through x v d.val) (v d) (digitAt _ z t)

def passesBlock (a : Ticket) (i : Fin 11) :=
  let c := (draw k a).1
  slotSafe k r D i ((routeOf k c).site (4*i.val)) (letter k i c) ((draw k a).2.1 i)

theorem passIff (a : Ticket) (i : Fin 11) :
    passesBlock k r D a i ↔
    noRankHit k r D (routeOf k (draw k a).1) i ((draw k a).2.1 i) := by
  apply forall_congr'
  intro d
  dsimp only
  rw [letterDir k i _ d,throughEq k i _ d.val (by omega)]

def smooth (w : ℚ) : Factors where
  block i x v z := if slotSafe k r D i x v z then 1 else w
  last x y := if endSafe k r D (PhysicalRanks.realize x y) then 1 else w

theorem smoothAmount (w : ℚ) (a : Ticket) :
    (smooth k r D w).amount k a =
    (∏ i,if passesBlock k r D a i then 1 else w) *
    (if endSafe k r D (Event.terminal k a) then 1 else w) := by
  unfold Factors.amount Factors.factorsAt smooth
  dsimp only
  rw [sameEnd]
  rfl

theorem smoothIff (j : ℕ) (a : Ticket) (valid : ∀ z ∈ D,allowedAtom z) :
    ((∀ i,passesBlock k r D a i) ∧ endSafe k r D (Event.terminal k a)) ↔
    (∀ z ∈ D,¬fires k j r a z) := by
  simp_rw [passIff]
  rw [←wordSlots,onTicket,rowIff _ _ _ _ _ valid]

theorem silence (j : ℕ) (a : Ticket) (valid : ∀ z ∈ D,allowedAtom z) :
    (smooth k r D 0).amount k a = Masks.ind (∀ z ∈ D,¬fires k j r a z) := by
  rw [smoothAmount,←smoothIff k r D j a valid]
  change (∏ i,Masks.ind (passesBlock k r D a i)) * Masks.ind _ = _
  rw [←Masks.allProduct]
  simp only [Masks.ind]
  split_ifs <;> simp_all

def Factors.times (F G : Factors) : Factors where
  block i x v z := F.block i x v z * G.block i x v z
  last x y := F.last x y * G.last x y

theorem Factors.timesEq (F G : Factors) (a : Ticket) :
    (F.times G).amount k a = F.amount k a * G.amount k a := by
  unfold Factors.amount Factors.factorsAt Factors.times
  dsimp only
  rw [prod_mul_distrib]
  ring
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool)
theorem validOne (hj : j<44) (q : Probe) (h : selected j b q) :
    ∀ z ∈ compileProbe k j r q,allowedAtom z := by
  intro z hz
  exact validBatch k j r b {q} hj (fun t ht => by rw [mem_singleton.mp ht];exact h)
    _ (mem_biUnion.mpr ⟨q,mem_insert_of_mem (mem_singleton_self _),hz⟩)

theorem testBoost (hj : j<44) (q : Probe) (h : selected j b q) (w : ℚ) (hw : 1 ≤ w)
    (a : Ticket) :
    (if probe k j r a q then w else 1) ≤ (smooth k r (compileProbe k j r q) w).amount k a := by
  let D := compileProbe k j r q
  let y : Fin 11 → ℚ := fun i => if passesBlock k r D a i then 1 else w
  let z : ℚ := if endSafe k r D (Event.terminal k a) then 1 else w
  have low (i) : 1 ≤ y i := by unfold y;split <;> first | exact le_rfl | exact hw
  have up : 1 ≤ z := by unfold z;split <;> first | exact le_rfl | exact hw
  have pp : 1 ≤ ∏ i,y i := one_le_prod (fun i _ => low i)
  rw [smoothAmount]
  change _ ≤ (∏ i,y i)*z
  split
  · rename_i e
    by_cases l : endSafe k r D (Event.terminal k a)
    · have u : ¬∀ i,passesBlock k r D a i := by
        intro g
        obtain ⟨m,p,f⟩ := (probeHit k j r a q).mp e
        exact (smoothIff k r D j a (validOne k j r b hj q h)).mp ⟨g,l⟩ m p f
      obtain ⟨i,hi⟩ := not_forall.mp u
      apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans pp) up)
      rw [←mul_prod_erase _ y (mem_univ i),show y i=w by simp [y,hi]]
      exact le_mul_of_one_le_right (zero_le_one.trans hw) (one_le_prod fun t _ => low _)
    rw [show z=w by simp [z,l]]
    exact le_mul_of_one_le_left (zero_le_one.trans hw) pp
  exact one_le_mul_of_one_le_of_one_le pp up

def Factors.family (U : Finset Probe) (F : Probe → Factors) : Factors where
  block i x v z := ∏ q ∈ U,(F q).block i x v z
  last x y := ∏ q ∈ U,(F q).last x y

theorem Factors.familyEq (U : Finset Probe) (F : Probe → Factors) (a : Ticket) :
    (Factors.family U F).amount k a = ∏ q ∈ U,(F q).amount k a := by
  unfold Factors.amount Factors.factorsAt Factors.family
  dsimp only
  rw [prod_mul_distrib,prod_comm]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
