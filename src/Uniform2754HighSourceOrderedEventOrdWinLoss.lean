import Uniform2754HighSourceOrderedEventOrdProbeKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

abbrev Days := Finset (Fin 4)

def loses (pat : Pat) (T : Days) : ℚ :=
  if ∀ i ∈ T, pat i = false then 1 else 0

theorem loses_add (pat : Pat) (d : Fin 4) (T : Days) :
    loses pat (insert d T) = loses pat T * (if pat d then 0 else 1) := by
  cases h : pat d <;> simp [loses,h]

variable (k : Fin 3) (a : ℕ) (p : Phase) (S : Res) (z : ℚ)

/-- T records comparisons already required to be strict losses for
the helper. Only the companion follow branch can add a comparison. -/
def winValue (w : Days → ℚ) : ℕ → Days → Bool → ℚ
  | 0, T, c => w T * z^c.toNat
  | n+1, T, c =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    if c then
      if S d then winValue w n (insert d T) true / 2
      else (winValue w n T false + winValue w n T true)/2
    else stay k a p S d * winValue w n T false + dailyRate k (a+d.val) * winValue w n T true

theorem win_single (pat : Pat) (n : ℕ) (T : Days) (c : Bool) :
    winValue k a p S z (loses pat) n T c =
      loses pat T * probeValue k a pat p S z n c := by
  induction n generalizing T c with
  | zero => rfl
  | succ n ih =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    cases c
    · simp only [winValue,probeValue,Bool.false_eq_true,ite_false,ih]
      ring
    cases hd : S d <;> cases hp : pat d <;>
      dsimp only [d] at hd hp <;>
      simp [winValue,probeValue,ih,loses_add,allowBit,hd,hp] <;>
      ring

#print axioms win_single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
