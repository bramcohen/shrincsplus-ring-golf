import Uniform2754HighSourceOrbitRankWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Digits
variable {X : Type} [Fintype X] (D : Digits X)
def splitBit (a : ℕ) (i : Fin 4) : ℚ :=
  if a ≤ i.val then 1/2^(i.val-a+1) else 0
theorem splitPos (a : ℕ) (i : Fin 4) : 0 ≤ splitBit a i := by
  unfold splitBit
  split <;> positivity

def centered (a : ℕ) : RankLaw ((Fin 4 × X) ⊕ (Unit × X)) :=
  merge (mix (splitBit a) (splitPos a) (fun i => D.segment a i.val {i} false))
    (mix (fun _ : Unit => 1/2^(4-a)) (fun _ => by positivity) (fun _ => D.segment a 4 ∅ true))

def gone (a : ℕ) (A : WordMask) :=
  ∑ i : Fin 4,splitBit a i * (if i∉A then D.test a i.val A else 0)

def kept (a : ℕ) (A : WordMask) := D.test a 4 A / 2^(4-a)

theorem centeredGone (a : ℕ) (A : WordMask) :
    (D.centered a).rate A false = D.gone a A := by
  simp [centered,mergeRate,mixRate,window,gone]
theorem centeredKept (a : ℕ) (A : WordMask) :
    (D.centered a).rate A true = D.kept a A := by
  simp [centered,mergeRate,mixRate,window,kept,div_eq_mul_inv,mul_comm]
#print axioms centeredGone
#print axioms centeredKept
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
