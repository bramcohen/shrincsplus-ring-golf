import Uniform2754HighSourceOrderedEventOrdProbeRecur

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Phase) (S : Res) (z : ℚ)

theorem cost_probe (n : ℕ) (hn : n ≤ 4) (m : Res) (c : Bool) :
    cost k a pat p (probe S z) n m c =
      through S (4-n) m * probeValue k a pat p S z n c := by
  induction n generalizing m c with
  | zero => cases p <;> rfl
  | succ n ih =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    have he : 4-n = d.val+1 := by change 4-n = 3-n+1; omega
    have hd : 4-(n+1) = d.val := by change 4-(n+1) = 3-n; omega
    have hu : ∀ b c, cost k a pat p (probe S z) n (Function.update m d b) c =
        through S d.val m * allowBit S d b * probeValue k a pat p S z n c := by
      intro b e
      rw [ih (by omega),he,through_step]
    rw [cost_step,probeValue,hd]
    cases c
    · change offFormula p d _ (cost _ _ _ _ _ n (Function.update m d false) false)
        (cost _ _ _ _ _ n (Function.update m d true) false)
        (cost _ _ _ _ _ n (Function.update m d false) true) = _
      rw [hu,hu,hu,allow_false,mul_one]
      exact off_probe k a p S d _ _ _
    change (cost _ _ _ _ _ n (Function.update m d true) false +
      cost _ _ _ _ _ n (Function.update m d (pat d)) true)/2 = _
    rw [hu,hu]
    change _ = through S d.val m *
      ((allowBit S d true * probeValue k a pat p S z n false +
        allowBit S d (pat d) * probeValue k a pat p S z n true)/2)
    ring

theorem ref_probe (i : Helper) :
    refValue k a p i (probe S z) = probeValue k a i.pattern p S z 4 i.companion := by
  have h := cost_probe k a i.pattern p S z 4 le_rfl (fun _ => false) i.companion
  rw [Nat.sub_self,through_zero,one_mul] at h
  cases p <;> exact h

#print axioms ref_probe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
