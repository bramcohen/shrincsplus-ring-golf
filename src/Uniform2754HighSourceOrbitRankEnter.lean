import Uniform2754HighSourceOrbitRankLive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Digits
variable {X : Type} [Fintype X] (D : Digits X)
def allowed (M : WordMask) (i : Fin 4) : Prop := ∀ j∈M, j.val+1 ≠ i.val
def entryBit (M : WordMask) (i : Fin 4) : ℚ := if allowed M i then 1/2 else 0
theorem entryPos (M : WordMask) (i : Fin 4) : 0 ≤ entryBit M i := by
  unfold entryBit
  split <;> norm_num

def arrived (M : WordMask) :=
  mix (entryBit M) (entryPos M) fun i =>
    merge (merge (D.segment i.val i.val {i} false)
      (D.segment i.val (i.val+1) ∅ false)) (D.centered (i.val+1))

def arrivalGone (M A : WordMask) :=
  ∑ i : Fin 4,entryBit M i * (Masks.ind (i∉A) + D.test i.val (i.val+1) A + D.gone (i.val+1) A)

def arrivalKept (M A : WordMask) :=
  ∑ i : Fin 4,entryBit M i * D.kept (i.val+1) A

theorem arrivalGoneEq (M A : WordMask) :
    (D.arrived M).rate A false = D.arrivalGone M A := by
  simp [arrived,mixRate,mergeRate,centeredGone,window,arrivalGone,emptyTest,Masks.ind]
  apply sum_congr rfl
  intro i _
  by_cases p : i∈A <;> simp [p]
theorem arrivalKeptEq (M A : WordMask) :
    (D.arrived M).rate A true = D.arrivalKept M A := by
  simp [arrived,mixRate,mergeRate,centeredKept,window,arrivalKept]
#print axioms arrivalGoneEq
#print axioms arrivalKeptEq
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
