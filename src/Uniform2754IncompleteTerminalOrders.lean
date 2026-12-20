import Uniform2754IncompleteTerminalOrder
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
abbrev LabelOrder (s : Finset (Fin n)) := Equiv.Perm (Fin s.card)

def labelAt (s : Finset (Fin n)) (σ : LabelOrder s) : Fin s.card ≃ ↥s :=
  σ.trans (number s).symm

def patternOf (s u : Finset (Fin n)) (σ : LabelOrder s) (i : Fin s.card) :=
  decide ((labelAt s σ i).val ∈ u)

def markedAt (s u : Finset (Fin n)) (σ : LabelOrder s) :=
  univ.filter fun i => patternOf s u σ i = true

theorem patternMem (s u : Finset (Fin n)) (σ : LabelOrder s) (i : Fin s.card) :
    i ∈ markedAt s u σ ↔ σ i ∈ markedNames s u := by
  have a := numbered (u:=u) (labelAt s σ i)
  simp only [labelAt,Equiv.trans_apply,Equiv.apply_symm_apply] at a
  rw [markedAt,mem_filter]
  rw [and_iff_right (mem_univ _),patternOf,decide_eq_true_iff]
  exact a.symm

theorem patternCard (s u : Finset (Fin n)) (σ : LabelOrder s) :
    (markedAt s u σ).card = (s ∩ u).card := by
  have e : (markedAt s u σ).image σ = markedNames s u := by
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simp [patternMem]
  rw [←markedCard,←e,card_image_of_injective _ σ.injective]

theorem patternBound (s u : Finset (Fin n)) (σ : LabelOrder s) :
    (univ.filter fun τ : LabelOrder s => patternOf s u τ = patternOf s u σ).card ≤
      (s ∩ u).card.factorial * (s.card-(s ∩ u).card).factorial := by
  let V := univ.filter fun τ : LabelOrder s => patternOf s u τ = patternOf s u σ
  let f : ↥V → Orders s u (markedAt s u σ) := fun τ =>
    ⟨τ.val.toEmbedding,fun i => by
      change τ.val i ∈ markedNames s u ↔ _
      rw [←patternMem,markedAt,markedAt,(mem_filter.mp τ.property).2]⟩
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact congrArg (fun o : Orders s u (markedAt s u σ) => o.val i) h
  have l := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,ordersCard rfl (patternCard s u σ)] at l
  exact l

#print axioms patternBound
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
