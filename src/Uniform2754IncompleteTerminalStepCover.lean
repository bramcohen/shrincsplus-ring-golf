import Uniform2754IncompleteTerminalDoubleSplit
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
open _root_.Uniform2754.IncompleteEndFold (WordBlock wordKernel)
variable {X : Type}

abbrev StageKey (n : ℕ) := Σ _ : StepIndex, Σ _ : Finset (Fin n), Finset (Fin n)

def stageKeys (K S U : Finset (Fin n)) : Finset (StageKey n) :=
  (indices 28 (endState K S U)).sigma fun
    | (_,⟨v,_,h,r,d⟩) => doubleSplit S U v h r d

def stageBill (B : WordBlock) (F : FoldState → ℚ≥0) (K S U : Finset (Fin n)) :
    StageKey n → ℚ
  | ⟨(m,⟨v,i,h,r,d⟩),V,H⟩ =>
    factor v r * factor h d * residual S U V H *
      (stepValue B F (endState K S U) (m,⟨v,i,h,r,d⟩) : ℚ)

theorem stageSum (B : WordBlock) (cap : B.cap = 28) (F : FoldState → ℚ≥0)
    (K S U : Finset (Fin n)) :
    ∑ z ∈ stageKeys K S U, stageBill B F K S U z ≤
      factor S.card (S ∩ U).card * (wordKernel B F (endState K S U) : ℚ) := by
  rw [stageKeys,sum_sigma,←stepSum,cap,NNRat.cast_sum,mul_sum]
  apply sum_le_sum
  rintro ⟨m,v,i,h,r,d⟩ _
  exact doubleSum S U v h r d _ (by positivity)

def stageKey (U : Finset (Fin n)) (m i : ℕ) (V H : Finset (Fin n)) : StageKey n :=
  ⟨(m,⟨V.card,i,H.card,(V ∩ U).card,(H ∩ U).card⟩),V,H⟩

theorem stageKeyMem {K S V H : Finset (Fin n)} (U : Finset (Fin n)) (small : n ≤ 28)
    (dis : Disjoint K S) (a : V ⊆ S) (b : H ⊆ S \ V) {m i : ℕ}
    (mask : m < 16) (live : i ≤ V.card + K.card) :
    stageKey U m i V H ∈ stageKeys K S U :=
  mem_sigma.mpr ⟨(limits small dis a b U mask live).1,doubleMem a b⟩

#print axioms stageSum
#print axioms stageKeyMem
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
