import Uniform2754IncompleteTerminalRun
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
open _root_.Uniform2754.IncompleteWord (liveLen Law live liveMask sendMask)
open Partial.EndWord (tableMask)

def spent : Run → ℕ
  | .dark => 0
  | .initial d => liveLen 0 d
  | .joins i d => liveLen (i+1) d + 1
  | .visit _ | .send _ => 1

def runLaw (p : ℕ → ℚ≥0) (u : Run) : Law := fun M s =>
  ∑ m ∈ range 16, if tableMask u m = M ∧ survives u = s then
    p m * 2⁻¹ ^ spent u else 0

theorem sameIf {P : Prop} {u v : ℚ≥0} {d e : Decidable P} :
    @ite _ P d u v = @ite _ P e u v := by rw [Subsingleton.elim d e]

theorem initialLaw (p : ℕ → ℚ≥0) (M : ℕ) (s : Bool) :
    (∑ d ∈ range 5, runLaw p (.initial d) M s) = live p 0 M s := by
  unfold runLaw live
  rw [sum_comm]
  simp only [tableMask,survives,spent,Nat.zero_le,true_and]
  refine sum_congr rfl fun m _ => sum_congr rfl fun d _ => ?_
  exact sameIf

theorem joinLaw (p : ℕ → ℚ≥0) (j M : ℕ) (s : Bool) :
    (∑ d ∈ range 5, if j < d then runLaw p (.joins j d) M s else 0) =
      live p (j+1) M s * 2⁻¹ := by
  rw [live,sum_comm (s:=range 16) (t:=range 5),sum_mul]
  apply sum_congr rfl
  intro d _
  rw [sum_mul]
  by_cases h : j < d
  · simp only [if_pos h,runLaw,tableMask,survives,spent,show j+1 ≤ d from h,true_and]
    apply sum_congr rfl
    intro m _
    rw [ite_mul,zero_mul,pow_succ,mul_assoc]
    exact sameIf
  simp [h,show ¬ j+1 ≤ d from h]

theorem freshRuns (p : ℕ → ℚ≥0) (one : ∑ m ∈ range 16, p m = 1) (j M : ℕ) (s : Bool) :
    runLaw p (.visit j) M s + runLaw p (.send j) M s +
      (∑ d ∈ range 5, if j < d then runLaw p (.joins j d) M s else 0) =
        _root_.Uniform2754.IncompleteWord.fresh p j M s := by
  rw [joinLaw,_root_.Uniform2754.IncompleteWord.fresh]
  simp only [runLaw,tableMask,survives,spent,pow_one]
  by_cases h : 15 ^^^ 2^j = M ∧ false = s
  · simp only [if_pos h,←sum_mul,one,one_mul]
  simp only [if_neg h,sum_const_zero]

#print axioms initialLaw
#print axioms freshRuns
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
