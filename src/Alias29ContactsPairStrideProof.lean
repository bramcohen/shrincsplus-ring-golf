import Alias29ContactsPairStridePoly
import Alias29ContactsPairBare
import Alias29ContactsPairBareSlots
import Alias29ContactsPairPrimitive
import Alias29ContactsPairGatherLookup
import Alias29ContactsPairKernelVectorEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11500
section
section
section
section
section
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
variable (u b k : ℕ) (m : Mask) (v : Bool) (R : ℕ)
def unitAsk (j : Bool) (i : Fin 4) :=
  if j then (if i.val<starts u b then 0 else 128*(16+vacantSize v R i)) else 2

theorem unitAskEq (i : Fin 4) :
    (∑ x, openSeat u b v R m i x) = unitAsk u b v R (masksEquiv m i) i := by
  by_cases h : i∈m
  · have z := seatDigitsEq u b v (unrestricted b) R (highQuad b) m i
    rw [if_pos h] at z
    have t (x : Bool) : seat u b m v (unrestricted b) R i x =
        (radix b)^2*openSeat u b v R m i x := by
      unfold unrestricted
      simp only [seat,openSeat,h,if_true,vacantBooth,
        prod_mul_distrib,prod_const,card_univ,Fintype.card_bool]
    simp only [t,←mul_sum,forceDigit,slotBase] at z
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (limits b).1 2)
    rw [z]
    simp only [unitAsk,masksEquiv,Equiv.coe_fn_mk,decide_eq_true h,if_true]
    split <;> ring
  simp [h,openSeat,masksEquiv,unitAsk]

def askGroup (x : Masks.Mask) :=
  (15+R)^k * (unitAsk u b v R (x 0) 0 * (unitAsk u b v R (x 1) 1 *
    (unitAsk u b v R (x 2) 2*unitAsk u b v R (x 3) 3)))
theorem askGroupEq : openCommon u b k m v R = askGroup u b k v R (masksEquiv m) := by
  simp only [openCommon,centerBase,unitAskEq,askGroup,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rfl
#print axioms askGroupEq
end

open Contacts Paths Finset _root_.Alias29
open scoped Classical
theorem feeFact (C f g s : ℕ) :
    f * g * (C * s) = C * (if f=0 then 0 else if s=0 then 0 else f*g*s) := by
  by_cases y : f=0
  · simp [y]
  by_cases z : s=0
  · simp [z]
  rw [if_neg y,if_neg z]
  ring
variable (u b k d e : ℕ) (wide v : Bool) (R : ℕ)
def award (m : Mask) :=
  if wide then openMix u b k m v R d else openLocal u b k (lanes e (d-e)) m v R

theorem awardEq (x : Masks.Mask) :
    award u b k d e wide v R (fromBits x) =
    (15+R)^k * PairLite.Bare.charge (starts u b) d e wide v R (x 0) (x 1) (x 2) (x 3) := by
  have z : 2*(fromBits x).card = roleCount x true + roleCount x false := by
    rw [←demandSum,roleCountEq,roleCountEq,fromBits,Equiv.apply_symm_apply]
  have y : masksEquiv (fromBits x) = x := masksEquiv.apply_symm_apply _
  cases wide
  · simp only [award,Bool.false_eq_true,if_false,openLocal,room,fees,Fintype.prod_bool,
      lanes,if_true,roleCountEq,y,bandBase,askGroupEq,askGroup]
    rw [feeFact]
    simp only [PairLite.Bare.charge,Bool.false_eq_true,if_false,fallLite]
    rfl
  simp only [award,if_true,openMix,z,bandBase,askGroupEq,askGroup,y]
  rw [feeFact]
  simp only [PairLite.Bare.charge,if_true,fallLite]
  rfl
#print axioms awardEq
end

open Contacts Paths Finset _root_.Alias29
open scoped Classical
variable (u b k d e : ℕ) (wide i o : Bool) (tag : Fin 3) (R : ℕ)
def blank (x a c r : Bool) :=
  let f := fun v => PairLite.Bare.charge (starts u b) d e wide v R x a c r
  if x || a || c || r then (if tag.val=2 then f false + f true else 0)
  else if tag.val=0 then 8*f true else if tag.val=1 then 4*(f false-f true) else 0
theorem blankEq (a c r : Bool) :
    lineItem (fromBits ![i,a,c,r])
      (award u b k d e wide false R (fromBits ![i,a,c,r]))
      (award u b k d e wide true R (fromBits ![i,a,c,r])) tag =
      (15+R)^k * blank u b d e wide tag R i a c r := by
  rw [awardEq,awardEq,lineScale,simpleLineEq]
  unfold simpleLine blank
  fin_cases tag <;> rfl

theorem claimEq :
    vacantEval u b k d e wide i o tag R =
      PairLite.Bare.run (starts u b) k d e wide R i tag.val := by
  let F := fun (m _ : Mask) => lineItem m
    (award u b k d e wide false R m) (award u b k d e wide true R m) tag
  apply Eq.trans (splitPending i o F)
  simp only [F,blankEq,trio,PairLite.Bare.run,PairLite.Bare.claim,mul_add]
  rfl
#print axioms claimEq
end

open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
theorem facEq (j : ℕ) : PairLite.fac j=j.factorial := by
  induction j with
  | zero => rfl
  | succ j ih => rw [PairLite.fac,Nat.factorial_succ,ih]
theorem chooseEq (n j : ℕ) : PairLite.choose n j=n.choose j := by
  rw [PairLite.choose,fallLite,facEq,Nat.choose_eq_descFactorial_div_factorial]

variable (A : Lookup) (u b k d e : ℕ) (wide i o : Bool) (tag : Fin 3) (s : ℕ)
theorem highRead (he : e≤d) (hs : s≤k+d) (p : 7≤k+d) :
    PairLite.broad u b k d e wide i tag.val s = estimate u b k d e wide 7 i o tag s := by
  let R := PairLite.basis u b k d e wide i tag.val
  have z : (radix b)^(k+d+1) * vacantEval u b k d e wide i o tag 1 < R := by
    rw [claimEq]
    exact Nat.le_max_left ((radix b)^(k+d+1)*PairLite.Bare.run (starts u b) k d e wide 1 i tag.val + 1) (2^(20*(k+d)+130))
  rw [←vacantRead _ _ _ _ _ _ _ _ _ _ _ _ p he hs z,claimEq]
  apply Eq.trans _ (PairedMatrix.field_eq R _ s)
  rfl

theorem lowRead (h : Complete A) (he : e≤d) (hs : s≤k+d) (p : k+d<7) :
    PairLite.narrow A u b k e (d-e) i o tag.val s =
      channel u b k (lanes e (d-e)) false i o s tag :=
  loadFieldEq A h u b k e (d-e) i o tag s (by omega) (by omega)

theorem kernelRead (h : Complete A) (he : e≤d) (hs : s≤k+d) :
    PairLite.kernel A u b k d e wide i o tag.val s =
      estimate u b k d e wide 7 i o tag s := by
  rw [PairLite.kernel]
  split
  · exact highRead _ _ _ _ _ _ _ _ _ _ he hs (by assumption)
  rename_i y
  have p := not_le.mp y
  cases wide
  · simp only [estimate,Bool.false_eq_true,if_false,bandSpread,decide_eq_false y]
    exact lowRead _ _ _ _ _ _ _ _ _ _ h he hs p
  simp only [estimate,if_true,allSpread,mixChannel,mix,decide_eq_false y,accFast,
    _root_.Alias29.CDF.acc_eq,chooseEq]
  apply sum_congr rfl
  intro j hj
  rw [lowRead _ _ _ _ _ _ _ _ _ _ h (Nat.le_of_lt_succ (mem_range.mp hj)) hs p]
#print axioms kernelRead
end

open Contacts Paths Finset _root_.Alias29
open scoped Classical
variable (A : Lookup) (u b q : ℕ) (w : Window) (d e : ℕ) (wide i j : Bool) (B : Bill)
def source (k : ℕ) : Spread :=
  fun a o t => PairLite.kernel A u b k d e wide a o t.val

def output :=
  weightedChannels (w.k+d) (source A u b d e wide w.k)
    (future q w i j (w.k+d) B) i

theorem outputEq (h : Complete A) (he : e≤d) :
    output A u b q w d e wide i j B =
    weightedChannels (w.k+d) (estimate u b w.k d e wide 7)
      (future q w i j (w.k+d) B) i := by
  unfold output weightedChannels source
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro o _
  exact congrArg (· * _) (kernelRead A u b w.k d e wide i o t s h he (Nat.le_of_lt_succ (mem_range.mp hs)))

theorem outputLocal (h : Complete A) (he : e≤d) :
    output A u b q w d e false i j B =
      rowsOf u b q w i j (lanes e (d-e)) B (decide (7≤w.k+d)) := by
  rw [outputEq _ _ _ _ _ _ _ _ _ _ _ h he,bandWeight _ _ _ _ _ _ _ _ _ _ he]
  rfl

theorem outputWide (h : Complete A) (k : ℕ) (F : ℕ → Bill) :
    output A u b q (origin k) d 0 true i j (F d) =
      mixedHead u b q k i j F 7 d := by
  rw [outputEq _ _ _ _ _ _ _ _ _ _ _ h (by omega),allWeight]
  rfl
#print axioms outputLocal
#print axioms outputWide
end

section
open Contacts Paths Finset _root_.Alias29
open scoped Classical
variable (A : Lookup) (u b q : ℕ) (w : Window) (d e : ℕ) (wide i j : Bool) (B : Bill)
def reward : PairLite.Gain :=
  fun o t s => B o (i || j || o || decide (t=2)) (advanceWindow w q (w.k+d) s t)

theorem rewardEq (o : Bool) (t : Fin 3) (s : ℕ) :
    reward q w d i j B o t.val s = future q w i j (w.k+d) B o t s := by
  fin_cases t <;> rfl

theorem contractEq (p : e<PairLite.groups wide d) :
    PairLite.contracted A u b w.k d wide i (reward q w d i j B) e =
    output A u b q w d e wide i j B := by
  rw [PairLite.contractedEq _ _ _ _ _ _ _ _ _ p]
  simp only [output,weightedChannels,source,rewardEq]

variable (F : ℕ → Bill)
theorem quoteEqLocal (h : Complete A) (p : e≤d) :
    PairLite.paid A u b w.k d false i (reward q w d i j (F d)) e =
      quoteAt u b q w i j F 7 d e := by
  rw [PairLite.paid,contractEq _ _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_of_le p),outputLocal _ _ _ _ _ _ _ _ _ _ h p]
  rfl
theorem quoteEqWide (h : Complete A) (k : ℕ) :
    mixedHead u b q k i j F 7 d ≤
      PairLite.paid A u b k d true i (reward q (origin k) d i j (F d)) 0 * costUnit b (k+d) := by
  have e : PairLite.contracted A u b k d true i (reward q (origin k) d i j (F d)) 0 =
      mixedHead u b q k i j F 7 d :=
    (contractEq A u b q (origin k) d 0 true i j (F d) (by simp [PairLite.groups])).trans
      (outputWide A u b q d i j h k F)
  rw [PairLite.paid,e]
  have := (limits b).1
  exact riseDiv_le _ (costUnit b (k+d)) (by unfold costUnit;positivity)
#print axioms quoteEqLocal
#print axioms quoteEqWide
end

open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
variable (A : Lookup) (h : Complete A) (u b k d : ℕ) (wide i : Bool)
include h

theorem keyEq (e X : ℕ) (he : e≤d) :
    key A u b k d e wide i X =
     ∑ j ∈ range (nr k d),PairLite.weights A u b k d wide i e j * X^j := by
  rw [key]
  split
  · rename_i p
    symm
    apply foldedValue (k+d+1) (PairLite.kernel A u b k d e wide i) X
      (Paths.radix b^(k+d+1)) (PairLite.Bare.run (starts u b) k d e wide (X^6) i)
    intro o t
    trans poly (k+d+1) (X^6) (estimate u b k d e wide 7 i o t)
    · apply sum_congr rfl
      intro s hs
      rw [kernelRead _ _ _ _ _ _ _ _ _ _ _ h he (Nat.le_of_lt_succ (mem_range.mp hs))]
    rw [vacantPoly _ _ _ _ _ _ _ _ _ _ _ p he,claimEq]
  split
  · subst X
    simp only [seriesAcc,one_pow,mul_one]
  exact seriesAcc _ _

theorem capitalEq : capital A u b k d wide i =
    sumRows (PairLite.groups wide d) (nr k d) (PairLite.weights A u b k d wide i) := by
  rw [capital,sumRows,seriesAcc,seriesAcc]
  apply sum_congr rfl
  intro e he
  have p : e≤d := by
    have := mem_range.mp he
    cases wide <;> simp [PairLite.groups] at this <;> omega
  simp only [keyEq A h u b k d wide i e 1 p,one_pow,mul_one,seriesAcc]

theorem slabEq : slab A u b k d wide i =
    PairLite.rows (stride k d) (nr k d) (PairLite.weights A u b k d wide i) (PairLite.groups wide d) := by
  simp only [slab,PairLite.rows,leftAcc]
  apply sum_congr rfl
  intro e he
  have p : e≤d := by
    have := mem_range.mp he
    cases wide <;> simp [PairLite.groups] at this <;> omega
  rw [keyEq A h u b k d wide i e _ p]

theorem slabPayEq (G : Gain) (e : ℕ) :
    slabPay A u b k d wide i G e = PairLite.paid A u b k d wide i G e := by
  simp only [slabPay,slabCost,capitalEq A h,slabEq A h,PairLite.paid,PairLite.contracted,PairLite.dot,PairLite.vec,stride]
#print axioms slabPayEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
