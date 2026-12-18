import Uniform2754ChainRadiusProofJointFitLong22
import Uniform2754ChainRadiusProofJointRoll22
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

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
open Wide.History2754.Draws
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Scalar MenuDP.BatchMenu.Scalar.Direct.Variable
namespace PackedRow.MenuDP.BatchMenu.Scalar.Direct.Variable.Card22x0
variable (L B : ℕ) (big regular : Bool)
theorem extendedCard (n : ℕ) (hn : n ≤ 22) :
    programWord (shape big) (fun i => transfer L (payAt big regular (offer i))) one
      521 (Draws.ceiling (ceilingDepth 0) pile) (floorDue 22 (Ordinary2754.cap 22) 0 22) n B =
      WarmMini.Tail.Card22x0.pay L B big regular n := by
  have h : Draws.ceiling (ceilingDepth 0) pile = 510 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 0 22 = 451 := by decide +kernel
  rw [h,k,←tableEq]
  exact valid510 L B big regular 521 451 n (by omega)
#print axioms extendedCard
end PackedRow.MenuDP.BatchMenu.Scalar.Direct.Variable.Card22x0
namespace PackedRow.MenuDP.BatchMenu.Scalar.Direct.Variable.Card22x1
variable (L B : ℕ) (big regular : Bool)
theorem extendedCard (n : ℕ) (hn : n ≤ 22) :
    programWord (shape big) (fun i => transfer L (payAt big regular (offer i))) one
      521 (Draws.ceiling (ceilingDepth 1) pile) (floorDue 22 (Ordinary2754.cap 22) 1 22) n B =
      WarmMini.Tail.Card22x1.pay L B big regular n := by
  have h : Draws.ceiling (ceilingDepth 1) pile = 510 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 1 22 = 413 := by decide +kernel
  rw [h,k,←tableEq]
  exact valid510 L B big regular 521 413 n (by omega)
#print axioms extendedCard
end PackedRow.MenuDP.BatchMenu.Scalar.Direct.Variable.Card22x1
namespace PackedRow.MenuDP.BatchMenu.Scalar.Direct.Variable.Card22x2
variable (L B : ℕ) (big regular : Bool)
theorem extendedCard (n : ℕ) (hn : n ≤ 22) :
    programWord (shape big) (fun i => transfer L (payAt big regular (offer i))) one
      521 (Draws.ceiling (ceilingDepth 2) pile) (floorDue 22 (Ordinary2754.cap 22) 2 22) n B =
      WarmMini.Tail.Card22x2.pay L B big regular n := by
  have h : Draws.ceiling (ceilingDepth 2) pile = 508 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 2 22 = 314 := by decide +kernel
  rw [h,k,←tableEq]
  exact valid508 L B big regular 521 314 n (by omega)
#print axioms extendedCard
end PackedRow.MenuDP.BatchMenu.Scalar.Direct.Variable.Card22x2
namespace PackedRow.MenuDP.BatchMenu.Scalar.Direct.Variable.Card22x3
variable (L B : ℕ) (big regular : Bool)
theorem extendedCard (n : ℕ) (hn : n ≤ 22) :
    programWord (shape big) (fun i => transfer L (payAt big regular (offer i))) one
      521 (Draws.ceiling (ceilingDepth 3) pile) (floorDue 22 (Ordinary2754.cap 22) 3 22) n B =
      WarmMini.Tail.Card22x3.pay L B big regular n := by
  have h : Draws.ceiling (ceilingDepth 3) pile = 508 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 3 22 = 160 := by decide +kernel
  rw [h,k,←tableEq]
  exact valid508 L B big regular 521 160 n (by omega)
#print axioms extendedCard
end PackedRow.MenuDP.BatchMenu.Scalar.Direct.Variable.Card22x3
namespace Duty
namespace LatePair
namespace Joint
namespace Long
open _root_.RadiusMini.Card
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Join
open MenuDP.BatchMenu.Scalar.Direct.Variable

theorem realize0 (L R n : ℕ) (big regular : Bool) (hn : n ≤ 22) :
    lateCard L 22 big (pass22 L big regular) 22 0 n R = card22 L R big regular 0 n := by
  have eq (A : Finset Wide.Ticket) :
      pass22 L big regular A = BatchMenu.transfer L (Card22x0.payAt big regular A) := by
    cases regular <;> simp only [pass22,ordinaryExact,latePass,Card22x0.payAt,
      Bool.false_eq_true,if_false,if_true] <;> split
    all_goals first | rfl | (funext x n R; cases n <;> simp [BatchMenu.transfer])
  simp only [lateCard,Join.cards,eq]
  exact Card22x0.extendedCard L R big regular n hn

theorem realize1 (L R n : ℕ) (big regular : Bool) (hn : n ≤ 22) :
    lateCard L 22 big (pass22 L big regular) 22 1 n R = card22 L R big regular 1 n := by
  have eq (A : Finset Wide.Ticket) :
      pass22 L big regular A = BatchMenu.transfer L (Card22x1.payAt big regular A) := by
    cases regular <;> simp only [pass22,ordinaryExact,latePass,Card22x1.payAt,
      Bool.false_eq_true,if_false,if_true] <;> split
    all_goals first | rfl | (funext x n R; cases n <;> simp [BatchMenu.transfer])
  simp only [lateCard,Join.cards,eq]
  exact Card22x1.extendedCard L R big regular n hn

theorem realize2 (L R n : ℕ) (big regular : Bool) (hn : n ≤ 22) :
    lateCard L 22 big (pass22 L big regular) 22 2 n R = card22 L R big regular 2 n := by
  have eq (A : Finset Wide.Ticket) :
      pass22 L big regular A = BatchMenu.transfer L (Card22x2.payAt big regular A) := by
    cases regular <;> simp only [pass22,ordinaryExact,latePass,Card22x2.payAt,
      Bool.false_eq_true,if_false,if_true] <;> split
    all_goals first | rfl | (funext x n R; cases n <;> simp [BatchMenu.transfer])
  simp only [lateCard,Join.cards,eq]
  exact Card22x2.extendedCard L R big regular n hn

theorem realize3 (L R n : ℕ) (big regular : Bool) (hn : n ≤ 22) :
    lateCard L 22 big (pass22 L big regular) 22 3 n R = card22 L R big regular 3 n := by
  have eq (A : Finset Wide.Ticket) :
      pass22 L big regular A = BatchMenu.transfer L (Card22x3.payAt big regular A) := by
    cases regular <;> simp only [pass22,ordinaryExact,latePass,Card22x3.payAt,
      Bool.false_eq_true,if_false,if_true] <;> split
    all_goals first | rfl | (funext x n R; cases n <;> simp [BatchMenu.transfer])
  simp only [lateCard,Join.cards,eq]
  exact Card22x3.extendedCard L R big regular n hn

theorem cardProof (L R n : ℕ) (big regular : Bool) (i : Fin 4) (hn : n ≤ 22) :
    lateCard L 22 big (pass22 L big regular) 22 i n R = card22 L R big regular i n := by
  fin_cases i
  · exact realize0 L R n big regular hn
  · exact realize1 L R n big regular hn
  · exact realize2 L R n big regular hn
  · exact realize3 L R n big regular hn

theorem foldProof (L R : ℕ) (big : Bool) (l : List (Fin 4)) (n : ℕ) (hn : n ≤ 22) :
    Join.roll (fun i => (lateCard L 22 big (latePass L 22 big) 22 i,
      lateCard L 22 big (ordinaryExact L 22 big) 22 i)) l n R = fold22 L R big l n := by
  induction l generalizing n with
  | nil => rfl
  | cons i l ih =>
    rw [Join.roll,Join.foldPair,fold22,←listSums,ih 0 (by omega)]
    apply congrArg₂ (·+·)
    · exact congrArg (· * _) (cardProof L R n big false i hn)
    exact sum_congr rfl fun j hj => congrArg₂ (·*·)
      (cardProof L R j big true i (by rw [mem_range] at hj; omega)) (ih (n-j) (by omega))


open Bands.Cohorts.ChainRim
open _root_.Uniform2754.Small.Packed
set_option maxHeartbeats 200000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1500000
theorem ordinaryBack22 {m : Fin 16} (s4 : m ≠ 4) (s8 : m ≠ 8)
    (R h n : ℕ) (big : Bool) (hn : n ≤ 22) :
    BatchMenu.back 22 22 h (Bands.Cohorts.ChainRim.masked m) big n R = fold22 22 R big (slots22 m) n := by
  rw [backIdentity]
  have ok := (slotCheck m).1 s4 s8
  have norm := foldProof 22 R big (slots22 m) n hn
  unfold exactBack
  rw [(slotCheck m).2]
  cases e : Wide.History2754.firstLoss (fun i => i ∈ Bands.Cohorts.ChainRim.masked m) [0,1,2,3] with
  | none => exact norm
  | some i =>
    simp only [if_neg (ok i e)]
    exact norm

theorem ordinaryPrice22 {m : Fin 16} (s4 : m ≠ 4) (s8 : m ≠ 8)
    (h n a j : ℕ) (big : Bool) (hb : big=true) (hn : n ≤ 22) (ha : a ≤ 22) (hj : j ≤ 22) :
    finalRows 22 h (Bands.Cohorts.ChainRim.masked m) big n a j =
    limb (2^1440) (fold22 22 (2^1440) big (slots22 m) n) (a*23+j) := by
  subst big
  have small := fitLong m ⟨n,by omega⟩
  rw [←ordinaryBack22 s4 s8 _ h _ _ hn]
  exact (BatchMenu.read (backOk 22 22 h (Bands.Cohorts.ChainRim.masked m) true) _ n a j hn ha hj
    (by rw [ordinaryBack22 s4 s8 _ _ _ _ hn];exact small)).symm

#print axioms ordinaryPrice22
end Long
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
