import Uniform2754IncompleteWaveDelta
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
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteLaw (Spec)
variable {K V : Finset (Fin n)} {x : Fin n → Choice} {M I : ℕ}

def clearSlots (V : Finset (Fin n)) (x : Fin n → Choice) (M : ℕ) :=
  ∀ i ∈ V, clean (M%8) (lagAt 0 (x i).1) = true

def code (K V : Finset (Fin n)) (j : ℕ) (x : Fin n → Choice) (σ : LabelOrder V) :
    Record K.card V.card := ⟨j,wordCode K V ∅ x σ⟩

theorem valueFee (S : Spec) (sel : ℕ → Bool) (dis : Disjoint K V)
    (j : ℕ) (σ : LabelOrder V) (st : maskState (K ∪ V) x M)
    (live : (Terminal.liveSet (K ∪ V) x).card = I) :
    value S sel K.card V.card M I (code K V j x σ) =
      (wordFee S (filterPrice sel) 0 K V ∅ j x : ℚ) := by
  let p := filterPrice sel
  change (((recorded S p 0 false K V ∅ j x σ).atState M I 0 : ℚ≥0) : ℚ) = _
  rw [Trace.atState,if_pos,recordedFee S p 0 false K V ∅ dis]
  exact ⟨maskUnique (wordMask S p 0 false K V ∅ j x σ) st,(wordLive S p 0 false K V ∅ _ _ _ dis).trans live,
    (wordMarks S p 0 false K V ∅ j x σ).trans (by simp)⟩

theorem partFee (S : Spec) (dis : Disjoint K V)
    (j : ℕ) (σ : LabelOrder V) (st : maskState (K ∪ V) x M)
    (live : (Terminal.liveSet (K ∪ V) x).card = I) (good : Bool) (flag : good = true ↔ clearSlots V x M) :
    partValue S good K.card V.card M I (code K V j x σ) =
      (wordFee S (filterPrice every) 0 K V ∅ j x : ℚ) := by
  simp only [partValue,valueFee S _ dis j σ st live]
  by_cases yes : good = true
  · rw [if_pos yes]
    unfold wordFee
    congr 2
    apply prod_congr rfl
    intro i hi
    simp [filterPrice,every,flag.mp yes i hi]
  rw [if_neg yes]
  have bad := mt flag.mpr yes
  unfold clearSlots at bad
  push Not at bad
  obtain ⟨i,hi,h⟩ := bad
  have z : wordFee S (filterPrice (clean (M%8))) 0 K V ∅ j x = 0 := by
    unfold wordFee
    rw [prod_eq_zero hi,mul_zero]
    simp [filterPrice,h]
  rw [z,NNRat.cast_zero,sub_zero]

#print axioms partFee
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
