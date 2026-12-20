import Uniform2754IncompleteTerminalWordCode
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
open _root_.Uniform2754.IncompleteLaw (Spec)
open _root_.Uniform2754.IncompleteEndFold (tableOf)
variable {X : Type}

theorem wordMass (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r)
    (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (paid : Bool) (K V u : Finset (Fin n))
    (M I : ℕ) (A : Finset X) (j : X → ℕ) (x : X → Fin n → Choice) (f : X → ℚ)
    (mem : ∀ a ∈ A, j a < S.count ∧ legal K V paid (x a))
    (inj : ∀ a ∈ A, ∀ d ∈ A, j a = j d → (∀ i ∈ K ∪ V, x a i = x d i) → a = d)
    (fee : ∀ a ∈ A, ∀ σ : LabelOrder V, f a =
      (((histories S p b paid K.card V.card (j a)).read
        (wordCode K V u (x a) σ)).atState M I (V ∩ u).card : ℚ)) :
    ∑ a ∈ A, f a ≤ factor V.card (V ∩ u).card *
      (tableOf S p b paid K.card V.card M I (V ∩ u).card : ℚ) := by
  let H := histories S p b paid K.card V.card
  let T := (range S.count).sigma fun j => (H j).items
  let c := fun a σ => (⟨j a,wordCode K V u (x a) σ⟩ :
    Σ _ : ℕ, Tagged Choice (Chain Choice K.card) V.card)
  let g := fun z : Σ _ : ℕ, Tagged Choice (Chain Choice K.card) V.card =>
    ((H z.1).read z.2).atState M I (V ∩ u).card
  have bound : (V.card.factorial : ℚ) * ∑ a ∈ A, f a ≤
      factor V.card (V ∩ u).card * ∑ z ∈ T, (g z : ℚ) := by
    apply multiplicity V u A T c f _ (fun _ _ => by positivity)
    · intro a ha σ
      exact mem_sigma.mpr ⟨mem_range.mpr (mem a ha).1,wordMem S p b _ (mem a ha).2⟩
    · exact fee
    · intro a _ d _ σ τ h
      exact wordSame (congrArg (fun z : Σ _ : ℕ, Tagged Choice (Chain Choice K.card) V.card =>
        z.2) h)
    intro a ha d hd σ h
    exact inj a ha d hd (congrArg Sigma.fst h)
      (wordRecover (congrArg (fun z : Σ _ : ℕ, Tagged Choice (Chain Choice K.card) V.card =>
        z.2) h))
  have eq : ∑ z ∈ T, g z =
      (V.card.factorial : ℚ≥0) * tableOf S p b paid K.card V.card M I (V ∩ u).card := by
    unfold T
    rw [←historiesTable S hc hr,sum_sigma]
    rfl
  rw [←NNRat.cast_sum,eq,NNRat.cast_mul,NNRat.cast_natCast,mul_left_comm] at bound
  exact le_of_mul_le_mul_left bound (by positivity)

#print axioms wordMass
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
