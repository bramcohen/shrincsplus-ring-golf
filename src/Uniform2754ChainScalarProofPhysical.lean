import Uniform2754ChainScalarProofDiff
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
noncomputable section

abbrev Rows := ℕ → ℕ → ℕ → ℕ → ℚ

def wordEval (D : Rows) (k j : ℕ) (f : ℕ → ℕ → ℚ) :=
  ∑ i ∈ range (k+j+1), ∑ d ∈ range 5, D k j i d * f i d

def signedEval (b : Fin 11) (k j : ℕ) (f : ℕ → ℕ → ℚ) :=
  ∑ m, ∑ u ∈ range (k+1), ∑ v ∈ range (j+1),
    moment8 k j u v b m * delta8 (f (u+v)) (degree4 m)

def Realizes (D : Rows) := ∀ b : Fin 11, b=9 ∨ b=10 →
  ∀ k j f, signedEval b k j f = wordEval D k j f

def wordStep (D : Rows) (f : ℕ → ℕ → ℕ → ℚ) (d i l : ℕ) :=
  ∑ j ∈ range (l+1), (l.choose j:ℚ) *
    wordEval D i j (fun r e => f (d+e) r (l-j))

theorem secondStep {D : Rows} (w : Realizes D) (d i l : ℕ) :
    wordStep D terminal d i l =
    ∑ n, ∑ j ∈ range (l+1), ∑ u ∈ range (i+1), ∑ v ∈ range (j+1),
      ((l.choose j:ℚ) * moment8 i j u v 10 n) *
      delta8 (fun e => terminal (d+e) (u+v) (l-j)) (degree4 n) := by
  unfold wordStep
  rw [sum_comm (s:=univ)]
  simp_rw [←w 10 (Or.inr rfl),signedEval,mul_sum,←mul_assoc]

theorem secondDelta {D : Rows} (w : Realizes D) (m i l : ℕ) :
    delta8 (fun d => wordStep D terminal d i l) m =
    ∑ n, back8 (m+degree4 n) i l n := by
  simp_rw [secondStep w, deltaSum,deltaMul]
  unfold back8
  refine sum_congr rfl fun n _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [deltaTwice (fun z => terminal z (u+v) (l-j)),terminalDiff]

theorem physicalFactor {D : Rows} (w : Realizes D) (k h : ℕ) :
    table8 k h = wordStep D (wordStep D terminal) 0 k h := by
  unfold table8 wordStep
  simp only [Nat.zero_add]
  change _ = ∑ j ∈ range (h+1), (h.choose j:ℚ) *
    wordEval D k j (fun r e => wordStep D terminal e r (h-j))
  simp_rw [←w 9 (Or.inl rfl),signedEval,secondDelta w,mul_sum,←mul_assoc]
  rw [sum_comm (s:=range (h+1))]
  apply sum_congr rfl
  intro m _
  unfold mix8
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
#print axioms physicalFactor
end
end Uniform2754.ChainScalarProof
