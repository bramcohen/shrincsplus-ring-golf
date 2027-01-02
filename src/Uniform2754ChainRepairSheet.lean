import Uniform2754ChainRepairTable
import Uniform2754ChainRepairPass
import Uniform2754ChainRepairWeave
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {q z : ℕ} {E : ℕ → ℕ → ℚ} {C : ℕ → ℚ}
def normal (q z n B : ℕ) (C : ℕ → ℚ) (E : ℕ → ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),(∀ p∈R,p.support=U) →
    (∑ p∈R,avg (ordinaryCharge q z B E p) * p.fee q z B) ≤ C U.card * U.card.factorial

theorem normalCeiling (l : B=28 ∨ B=32) (m : correct n E)
    (u : normal q z n B C E) : Plan.repairedCeiling q z n k B C := by
  apply scalarCeiling l m
  intro U R h
  refine le_trans ?_ (u U R h)
  rw [div_le_iff₀ (by positivity),sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (p.nonneg _ _ _)
  refine le_trans (avgMono (ordinaryCap m p)) ?_
  rw [avg,avg,←mul_sum]
  exact le_of_eq (by ring)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paths
def splitDraw (v w : DrawRanks n) : DrawRanks n :=
  (AnyCut.refresh 8 v.1 w.1,fun i => AnyCut.refresh 8 (v.2 i) (w.2 i))

theorem splitTwice (v w : DrawRanks n) : splitDraw (splitDraw v w) (splitDraw w v) = v := by
  simp only [splitDraw,revertRank]

theorem splitAvg (f : DrawRanks n → ℚ) :
    avg f=avg (fun v => avg (fun w => f (splitDraw v w))) := by
  let op (x : DrawRanks n × DrawRanks n) := (splitDraw x.1 x.2, splitDraw x.2 x.1)
  have p : Function.Involutive op := by
    intro x
    simp only [op,splitTwice]
  exact averagePass f op p

theorem partDigit (x y : Rank) (d : Fin 4) (l : s=28 ∨ s=32) :
    digit (AnyCut.refresh 8 x y) (s+d.val) = digit (if s=28 then x else y) (s+d.val) := by
  have u : (s+d.val)/4<11 := by omega
  simp only [digit,AnyCut.refresh,Equiv.apply_symm_apply,Paths.ordinary,dif_pos u]
  rcases l with rfl|rfl
  · rw [if_pos (by omega : (28+d.val)/4<8),if_pos rfl]
  · rw [if_neg (by omega : ¬(32+d.val)/4<8),if_neg (by decide : (32:ℕ)≠28)]

theorem partMenu (q z : ℕ) (v w : DrawRanks n) (A : Finset (Fin n))
    (Y : Wide.Repair.Offer (Fin n)) (l : s=28 ∨ s=32) :
    menu q z s (splitDraw v w) A Y=menu q z s (if s=28 then v else w) A Y := by
  have eq (r : Fin n → Run) :
      holes s (splitDraw v w) A r=holes s (if s=28 then v else w) A r := by
    unfold holes
    apply List.filter_congr
    intro d _
    simp only [splitDraw,partDigit _ _ d l]
    split <;> rfl
  unfold menu
  simp_rw [eq]

theorem part28 (q z : ℕ) (v w : DrawRanks n) (A : Finset (Fin n))
    (Y : Wide.Repair.Offer (Fin n)) : menu q z 28 (splitDraw v w) A Y=menu q z 28 v A Y :=
  partMenu q z v w A Y (Or.inl rfl)

theorem part32 (q z : ℕ) (v w : DrawRanks n) (A : Finset (Fin n))
    (Y : Wide.Repair.Offer (Fin n)) : menu q z 32 (splitDraw v w) A Y=menu q z 32 w A Y :=
  partMenu q z v w A Y (Or.inr rfl)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

structure Sheet (n : ℕ) where
  A : Finset (Fin n)
  Y : Wide.Repair.Offer (Fin n)
  T : Finset (Fin n)

def front (p : Roles n) : Sheet n := ⟨p.A,p.ys.1,rest p⟩
def back (p : Roles n) : Sheet n := ⟨p.D,p.ys.2,p.T⟩

namespace Sheet
variable (x : Sheet n)
def support := x.T ∪ (x.A ∪ marksOf x.Y)
def fee (s q z : ℕ) := Wide.Repair.quote s q z x.A.card x.Y

def playLine (s q z : ℕ) (K : Option (Finset (Fin n))) (E : ℕ → ℕ → ℚ) (v : DrawRanks n) :=
  ∑ r∈(menu q z s v x.A x.Y).filter (fun r => ∀ k,K=some k → k=first r),
    floorCost s x.Y r x.T * terminalFee x.T (final r) E

def fare (s q z : ℕ) (K : Option (Finset (Fin n))) (E : ℕ → ℕ → ℚ) :=
  avg (x.playLine s q z K E) * x.fee s q z

theorem positive (s q z : ℕ) : 0≤x.fee s q z := quoteZero _ _ _ _ _
end Sheet

def fixed (q z n s : ℕ) (E O : ℕ → ℕ → ℚ) :=
  ∀ U K : Finset (Fin n),∀ R : Finset (Sheet n),(∀ x∈R,x.support=U) →
    (∑ x∈R,x.fare s q z (some K) E) ≤ terminalFee U K O

def looseStart (q z n s : ℕ) (E : ℕ → ℕ → ℚ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Sheet n),(∀ x∈R,x.support=U) →
    (∑ x∈R,x.fare s q z none E) ≤ C U.card * U.card.factorial

theorem splitOrder (p : Roles n) (q z : ℕ) (E : ℕ → ℕ → ℚ) :
    avg (ordinaryCharge q z 28 E p) =
    avg (fun v => ∑ r∈menu q z 28 v p.A p.ys.1,
      floorCost 28 p.ys.1 r (rest p) * avg (fun w => endsHere q z E p w (some (final r)))) := by
  rw [splitAvg]
  apply congrArg avg
  funext v
  simp only [ordinaryCharge,if_true,part28,endsHere,part32]
  have h := avgLinear (menu q z 28 v p.A p.ys.1)
    (fun r w => floorCost 28 p.ys.1 r (rest p) *
      endsHere q z E p w (some (final r)))
  simp only [Return.avgMultiple,endsHere] at h
  exact h

theorem fromBoth {p r : Roles n} (f : front p=front r) (b : back p=back r) : p=r := by
  rcases p with ⟨⟨_,_⟩,_,_,_⟩
  rcases r with ⟨⟨_,_⟩,_,_,_⟩
  simp only [front,back,Sheet.mk.injEq] at f b
  obtain ⟨rfl,rfl,_⟩ := f
  obtain ⟨rfl,rfl,rfl⟩ := b
  rfl
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
