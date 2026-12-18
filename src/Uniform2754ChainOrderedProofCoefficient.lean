import Uniform2754ChainScalarProofRows
import Uniform2754ChainOrderedProofCensus
import Uniform2754ChainOrderedProofFold
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option Elab.async false
set_option maxRecDepth 900
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}


namespace Census
local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _
open Reentry.Uniform2754.HighSource.Return.OrbitBill

theorem linearEval {I : Type} (G : Finset I) (w : I → ℚ) (f : I → ℕ → ℕ → ℚ)
    (B : Multiset Rates) (d c r : ℕ) :
    evaluate B (fun i j => ∑ a∈G,w a*f a i j) d c r =
      ∑ a∈G,w a * evaluate B (f a) d c r := by
  induction B using Multiset.induction_on generalizing d c r with
  | empty => by_cases h : d=0 <;> simp [evaluate,h]
  | @cons A B ih =>
    have eq (F : ℕ → ℕ → ℚ) : evaluate (A ::ₘ B) F=addEntry A (evaluate B F) := by
      simp [evaluate]
    simp only [eq,addEntry,ih]
    by_cases h : d=0
    · simp only [if_pos h,add_zero,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    simp only [if_neg h,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring

def priceMatrix (k : Fin 3) (j s d : ℕ) (F : ℕ → ℕ → ℚ) :=
  post k j s d (fun B => evaluate B F d 0 0)

def compressed (k : Fin 3) (n j s d : ℕ) (x : Ticket) (F : ℕ → ℕ → ℚ) :=
  foldVal (fun v : Rich k j => v.1.val.signals) (fun b v => v.1.val.rows b) n j 0 false
    (routeRate (offsetClass k j x) x) (priceMatrix k j s d F)

theorem collapse {I : Type} (G : Finset I) (w : I → ℚ) (f : I → ℕ → ℕ → ℚ)
    (k : Fin 3) (n j s d : ℕ) (x : Ticket) :
    foldPrice k n j s d x (fun B => ∑ a∈G,w a * evaluate B (f a) d 0 0) =
      compressed k n j s d x (fun i l => ∑ a∈G,w a*f a i l) := by
  have e : (fun B => ∑ a∈G,w a * evaluate B (f a) d 0 0) =
      (fun B => evaluate B (fun i l => ∑ a∈G,w a*f a i l) d 0 0) := by
    funext B
    exact (linearEval G w f B d 0 0).symm
  rw [e]
  rfl
#print axioms collapse

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.ChainScalarProof (directRealizes physicalFactor wordStep terminalDiff secondStep)

theorem fourBack (a b : ℕ) : Coins.Forty.due a b =
    wordStep _root_.Uniform2754.ChainScalarProof.direct _root_.Uniform2754.ChainScalarProof.terminal 0 a b := by
  rw [Coins.Forty.due,Coins.Visits.firstFare,Coins.Visits.kernelEq,secondStep directRealizes]
  simp only [Nat.zero_add,Coins.Visits.deltaEnd,terminalDiff]

theorem eightBack (a b : ℕ) : table8 a b =
    wordStep _root_.Uniform2754.ChainScalarProof.direct
      (wordStep _root_.Uniform2754.ChainScalarProof.direct _root_.Uniform2754.ChainScalarProof.terminal) 0 a b :=
  physicalFactor directRealizes a b
#print axioms fourBack
#print axioms eightBack

def coefficient (p : Fin 44) (d a b : ℕ) :=
  let G := templates (span p.val) d
  if p.val<36 then
    ∑ g∈G,(d.factorial:ℚ)*generationFactor p g * carrierEnd p g a b
  else if p.val<40 then
    ∑ g∈G,(d.factorial:ℚ)*Fourth.ending p g a b
  else
    ∑ g∈G,(d.factorial:ℚ)*Reentry.Uniform2754.HighSource.sizeFactor g.length*Close.ending p g a b

def cellValue (p : Fin 44) (k : Fin 3) (n s d : ℕ) :=
  avg (fun x => compressed k n p.val s d x (coefficient p d))

theorem earlyEq (p : Fin 44) (k : Fin 3) (n : ℕ) (m : Fin 9) (hi : p.val<36) :
    value k n p.val 36 (m.val+3) (basket p m)=cellValue p k n 36 (m.val+3) := by
  unfold value cellValue basket
  apply congrArg avg
  funext x
  unfold coefficient
  simp only [hi,if_true]
  exact collapse _ (fun g => ((m.val+3).factorial:ℚ)*generationFactor p g) (carrierEnd p) _ _ _ _ _ _

theorem middleEq (p : Fin 44) (k : Fin 3) (n : ℕ) (m : Fin 9) (lo : ¬p.val<36) (hi : p.val<40) :
    value k n p.val 40 (m.val+3) (Fourth.basket40 p m)=cellValue p k n 40 (m.val+3) := by
  unfold value cellValue Fourth.basket40
  apply congrArg avg
  funext x
  unfold coefficient
  simp only [lo,hi,if_false,if_true]
  exact collapse _ (fun _ => ((m.val+3).factorial:ℚ)) (Fourth.ending p) _ _ _ _ _ _

theorem lateEq (p : Fin 44) (k : Fin 3) (n d : ℕ) (lo : ¬p.val<40) :
    value k n p.val 44 d (Close.basket44 p d)=cellValue p k n 44 d := by
  unfold value cellValue Close.basket44
  apply congrArg avg
  funext x
  unfold coefficient
  simp only [lo,show ¬p.val<36 by omega,if_false]
  exact collapse _ (fun g : List Tile => (d.factorial:ℚ)*Reentry.Uniform2754.HighSource.sizeFactor g.length)
    (Close.ending p) _ _ _ _ _ _

def cap (p : Fin 44) (k : Fin 3) (i : Fin 28) :=
  if p.val<40 then
    ∑ m : Fin 9, if ordered p m then scale k i * (Load.unitCap k *
      cellValue p k (i.val+1) (if p.val<36 then 36 else 40) (m.val+3)) else 0
  else scale k i * (Load.unitCap k * ∑ d∈Icc 3 (i.val+1),cellValue p k (i.val+1) 44 d)

theorem directCap (k : Fin 3) (i : Fin 28) (lo : 32≤p.val) :
    Late.direct p k i ≤ cap p k i := by
  refine (directValue k i lo).trans_eq ?_
  unfold cap upperValue
  split
  next hi =>
    by_cases a : p.val<36
    · simp only [a,if_true,earlyEq p k _ _ a]
    simp only [a,if_false,middleEq p k _ _ a hi]
  next h => simp only [lateEq p k _ _ h]
#print axioms directCap

open _root_.Uniform2754.ChainScalarProof (wordNN directGood)
theorem skewNN (p : Fin 44) (g : List Tile) (a t : ℕ) :
    0≤coverage p g a t := by
  unfold coverage choices
  refine sum_nonneg fun S _ => mul_nonneg (prod_nonneg fun i _ => ?_) ?_
  · unfold fee
    positivity
  rw [eightBack]
  exact wordNN directGood (wordNN directGood _root_.Uniform2754.ChainScalarProof.terminalNN) _ _ _

theorem coefficientNN (p : Fin 44) (d a b : ℕ) : 0≤coefficient p d a b := by
  unfold coefficient
  dsimp only
  split
  · refine sum_nonneg fun g _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) ?_
    · unfold generationFactor
      split <;> positivity
    have h : 0≤(2:ℚ)^(36-(p.val+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    unfold carrierEnd
    exact div_nonneg (add_nonneg (skewNN ..) (mul_nonneg h
      (add_nonneg (skewNN ..) (mul_nonneg (by norm_num) (skewNN ..))))) (by positivity)
  split
  · exact sum_nonneg fun g _ => mul_nonneg (Nat.cast_nonneg _) (Fourth.endNN ..)
  refine sum_nonneg fun g _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (Close.endNN ..)
  unfold Reentry.Uniform2754.HighSource.sizeFactor
  split <;> norm_num
#print axioms coefficientNN

end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 170000
set_option maxRecDepth 900
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}


namespace Census
local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _
open Reentry.Uniform2754.HighSource.Return.OrbitBill

structure Nonnegative (r : Rates) : Prop where
  sel : 0 ≤ r.selected
  live : 0 ≤ r.joins
  away : 0 ≤ r.away
  fresh : 0 ≤ r.fresh

theorem formNN (k : Fin 3) (j t u s m : ℕ) : Nonnegative (form k j t u s m) := by
  let C := t≠0 ∧ u=0
  let R := u≠0
  let r := if R then t else if t=0 then 0 else j+1
  let base : ℚ := if C then 2 else if t=0 then 1 else dated (j+1) t (u:ℤ)
  have b : 0≤base := by unfold base; split_ifs <;> positivity
  have w : 0≤degreeScale k.val (j+1) :=
    le_trans zero_le_one (le_max_left _ _)
  have g : 0 ≤ guardUnits r := by unfold guardUnits; positivity
  let ready := R → u=0 ∨ 2049 < (1+u)*2^(s-t)
  let pick := if ¬C ∧ (R → cutoff s (s-(j+1)) t (u:ℤ) ≤ m) then
    base*(degreeScale k.val (j+1)/2048) else 0
  have q : 0≤pick := by unfold pick; split <;> positivity
  let a := if ¬C ∧ ready then Close.pointRate r else 0
  have z : 0≤a := by unfold a Close.pointRate;split <;> positivity
  by_cases e : s=44
  · unfold form
    dsimp only
    rw [if_pos e]
    refine ⟨q,?_,add_nonneg zero_le_one z,?_⟩
    · change 0≤ if C then Close.pointRate (j+1) else a
      split
      · unfold Close.pointRate;positivity
      exact z
    change 0 ≤ if C then 0 else (guardUnits r/2048)/(1+a)
    split <;> positivity
  unfold form
  dsimp only
  rw [if_neg e]
  refine ⟨q,?_,?_,?_⟩
  · change 0 ≤ if ready then (1:ℚ)/2^min 11 (s-r) else 0
    split <;> positivity
  · change 0 ≤ if C then (1:ℚ)-1/2^(s-(j+1)) else 1
    split
    · exact sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    exact zero_le_one
  change 0 ≤ if C then (if s=36 then 1/2^8 else 0) else max base (guardUnits r)/2048
  split_ifs <;> positivity

def NN (M : Matrix3) := ∀ d c r,0≤M d c r

theorem addNN {M : Matrix3} {a : Rates} (h : NN M) (q : Nonnegative a) :
    NN (addEntry a M) := by
  intro d c r
  unfold addEntry
  refine add_nonneg (add_nonneg (mul_nonneg q.away
    (add_nonneg (h ..) (mul_nonneg q.fresh (h ..)))) (mul_nonneg q.live (h ..))) ?_
  split
  · exact le_rfl
  exact mul_nonneg q.sel (h ..)

variable {V S : Type} (menu : Finset V) (w : V → ℚ) (key : V → Rates)
    (act : S → V → S) (fare : S → ℚ)

def ladder (M : Matrix3) : ℕ → S → Matrix3
  | 0,z => fun d c r => M d c r * fare z
  | n+1,z => fun d c r => ∑ v∈menu,
      w v * addEntry (key v) (ladder M n (act z v)) d c r

theorem distribute (a : Rates) (N : V → Matrix3) :
    addEntry a (fun d c r => ∑ v∈menu,w v * N v d c r) =
    fun d c r => ∑ v∈menu,w v * addEntry a (N v) d c r := by
  funext d c r
  by_cases h : d=0 <;> simp only [addEntry,h,if_true,if_false,add_zero,mul_sum,←sum_add_distrib] <;>
    exact sum_congr rfl fun v _ => by ring

theorem push (M : Matrix3) (a : Rates) (n : ℕ) (z : S) :
    ladder menu w key act fare (addEntry a M) n z =
      addEntry a (ladder menu w key act fare M n z) := by
  induction n generalizing z with
  | zero =>
    funext d c r
    simp only [ladder,addEntry]
    split <;> ring
  | succ n ih =>
    rw [ladder,ladder,distribute]
    funext d c r
    refine sum_congr rfl fun v _ => ?_
    rw [ih,LeftCommutative.left_comm (op:=addEntry) (key v) a]

theorem contract (ok : ∀ i∈menu,Nonnegative (key i)) (B : Multiset Rates) (F : ℕ → ℕ → ℚ) (h : NN (evaluate B F))
    (n d c r : ℕ) (z : S) :
    Reentry.Uniform2754.HighSource.LateCount.Full.advance menu w (fun p : Multiset Rates × S => fun v => (key v ::ₘ p.1,act p.2 v))
      (fun p => max 0 (evaluate p.1 F d c r)*fare p.2) n (B,z) =
      ladder menu w key act fare (evaluate B F) n z d c r := by
  induction n generalizing z B with
  | zero => simp only [Reentry.Uniform2754.HighSource.LateCount.Full.advance,ladder,max_eq_right (h ..)]
  | succ n ih =>
    rw [Reentry.Uniform2754.HighSource.LateCount.Full.advance,ladder]
    refine sum_congr rfl fun v hv => ?_
    have rel : evaluate (key v ::ₘ B) F=addEntry (key v) (evaluate B F) := by simp [evaluate]
    have p : NN (evaluate (key v ::ₘ B) F) := rel.symm ▸ addNN h (ok _ hv)
    rw [ih _ p,rel,push]
#print axioms contract
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
