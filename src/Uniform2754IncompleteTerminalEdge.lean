import Uniform2754IncompleteTerminalFees
import Uniform2754IncompleteTerminalReframe
import Uniform2754IncompleteGuardExpand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
open GuardTile (choicesAt)
variable {R : Roots} {a r i B : ℕ}

def quoteAt (p : ℕ → ℚ≥0 × ℚ≥0) (flag : Bool) (i : ℕ) : ℚ :=
  if flag then ((p i).2 : ℚ) else ((p i).1 : ℚ)

theorem laterQuote (ok : Rates R) (ha : a ≤ 8) (hi : i < 9)
    (flag : Bool) (hr : flag = true → 2 ≤ r ∧ r ≤ 28) :
    quoteAt (rates R a r 0) flag (i+1) ≤ quoteAt (rates R a r 0) flag i := by
  cases flag
  · have e (j : ℕ) : (rates R a r 0 j).1 = (2:ℚ≥0)^(a-j) := by
      unfold rates
      split_ifs <;> rfl
    simp only [quoteAt,Bool.false_eq_true,if_false,e,NNRat.cast_pow,NNRat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨lo,up⟩ := hr rfl
  have e (j : ℕ) (lj : j ≤ 9) : (rates R a r 0 j).2 = actual R a r j := by
    rw [rates,if_pos rfl,if_neg (by omega : r ≠ 0)]
    exact if_neg (by omega : ¬ 9 < j)
  simp only [quoteAt,if_true,e i (by omega),e (i+1) hi]
  exact ok.later a ha r lo up i hi

theorem guardFee (ok : Rates R) (ha : a ≤ 8) (lo : 36 ≤ B)
    (flag : Bool) (hr : flag = true → 2 ≤ r ∧ r ≤ 28)
    (bs : List Bool) {w : Role} (hw : allowed 44 w) :
    unitFee (rates R a r 0) flag (reframe B bs w) ≤
      (choicesAt w).card * quoteAt (rates R a r 0) flag (44-B) / 4 := by
  let p := rates R a r 0
  change quoteAt p flag (44-B+w.lag) / 2^w.bits.length ≤ _
  rcases GuardTile.cases44 hw with ⟨l,_,len⟩|⟨l,_,len⟩
  · rw [len,choicesAt,l]
    norm_num [p]
  rw [len,choicesAt,l]
  have d := laterQuote ok ha (by omega : 44-B < 9) flag hr
  norm_num [p]
  linarith

#print axioms guardFee
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
