import Uniform2754OutsideTripleResidual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

def minor (j : ℕ) : Occurrence := fun k n a r =>
  short j k n a r ∧ ¬shape j 3 k n a r

theorem minorWitness {j n : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}
    (u : minor j k n a r) : ∃ m, 4 ≤ m ∧ m ≤ min n 9 ∧ shape j m k n a r := by
  obtain ⟨⟨m,hm,h⟩,no⟩ := u
  obtain ⟨l,_,hi⟩ := capacity h
  have ne : m ≠ 3 := by rintro rfl; exact no h
  exact ⟨m,by omega,le_min (hi (by omega)) hm,h⟩

theorem shortSplit (j : ℕ) (k : Fin 3) (n : ℕ) :
    occurrenceCost (short j) k n =
      occurrenceCost (shape j 3) k n + occurrenceCost (minor j) k n := by
  unfold occurrenceCost
  rw [←avgPlus]
  apply congrArg avg
  funext a
  rw [←mul_add,←avgPlus]
  apply congrArg (fun y => Load.unitCap k * avg y)
  funext r
  by_cases h : shape j 3 k n a r
  · have s : short j k n a r := ⟨3,by decide,h⟩
    simp [Masks.ind,minor,h,s]
  simp [Masks.ind,minor,h]

theorem restSplit (j : ℕ) (k : Fin 3) (n : ℕ) :
    occurrenceCost (rest j) k n =
      occurrenceCost (minor j) k n + occurrenceCost (long j) k n +
        occurrenceCost (gapAt j) k n := by
  apply add_left_cancel (a := occurrenceCost (shape j 3) k n)
  rw [←deepSplit,splitDeep,fullSplit,shortSplit,add_assoc,add_assoc,add_assoc]

def insideRow (p : ℕ → Occurrence) (lo : ℕ) (j : Fin 44) : Rates := fun k i =>
  if inRange j ∧ lo ≤ i.val+1 then occurrenceCost (p j.val) k (i.val+1) else 0

def edge (j : Fin 44) : Prop := j.val = 0 ∨ 32 ≤ j.val

def edgeRow (j : Fin 44) : Rates := fun k i =>
  if edge j ∧ 3 ≤ i.val+1 then occurrenceCost (deepAt j.val) k (i.val+1) else 0

theorem minorZero (j n : ℕ) (k : Fin 3) (hn : n < 4) : occurrenceCost (minor j) k n = 0 := by
  have no (a : Bucket n) (r : Ticket) : ¬minor j k n a r := by
    intro e
    obtain ⟨m,l,h,_⟩ := minorWitness e
    omega
  simp [occurrenceCost,Masks.ind,no,avgConst]

theorem longZero (j : Fin 44) (h : inRange j) (n : ℕ) (k : Fin 3) (hn : n < 10) :
    occurrenceCost (long j.val) k n = 0 := by
  have hi : interior j.val := ⟨h.1,h.2.trans (by decide)⟩
  have no (a : Bucket n) (r : Ticket) : ¬long j.val k n a r :=
    fun e => (not_le.mpr hn) (longWitness hi e).1
  simp [occurrenceCost,Masks.ind,no,avgConst]

theorem rowSplit (j : Fin 44) : tableCost (residual j) =
    tableCost (insideRow minor 4 j) + tableCost (insideRow long 10 j) +
      tableCost (insideRow gapAt 3 j) + tableCost (edgeRow j) := by
  rw [←tablePlus,←tablePlus,←tablePlus]
  apply congrArg tableCost
  funext k i
  by_cases l : i.val+1 ≤ 2
  · simp [residual,insideRow,edgeRow,l,show ¬3 ≤ i.val+1 by omega,
      show ¬4 ≤ i.val+1 by omega,show ¬10 ≤ i.val+1 by omega]
  have h3 : 3 ≤ i.val+1 := by omega
  by_cases h : inRange j
  · have ne : ¬edge j := by unfold edge; unfold inRange at h; omega
    simp only [residual,insideRow,edgeRow,if_neg l,if_pos h,restSplit,h,h3,ne,true_and,
      false_and,if_false,if_true,add_zero]
    by_cases u : 4 ≤ i.val+1
    · rw [if_pos u]
      by_cases v : 10 ≤ i.val+1
      · rw [if_pos v]
      rw [if_neg v,longZero j h _ k (by omega)]
    rw [if_neg u,if_neg (show ¬10 ≤ i.val+1 by omega),minorZero _ _ k (by omega),
      longZero j h _ k (by omega)]
  have e : edge j ↔ ¬covers j := by unfold edge covers; unfold inRange at h; omega
  simp [residual,insideRow,edgeRow,remaining,h,h3,l,e]

def outsideMinor := ∑ j : Fin 44,tableCost (insideRow minor 4 j)
def outsideLong := ∑ j : Fin 44,tableCost (insideRow long 10 j)
def outsideGap := ∑ j : Fin 44,tableCost (insideRow gapAt 3 j)
def outsideEdge := ∑ j : Fin 44,tableCost (edgeRow j)

theorem residualSplit : totalResidual = outsideMinor + outsideLong + outsideGap + outsideEdge := by
  unfold totalResidual outsideMinor outsideLong outsideGap outsideEdge
  simp_rw [rowSplit,sum_add_distrib]

#print axioms residualSplit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
