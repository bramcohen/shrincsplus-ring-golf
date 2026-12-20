import Uniform2754IncompleteTerminalStepSum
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
variable {X : Type}

def doubleSplit (S U : Finset (Fin n)) (v h r d : ℕ) :=
  (splits S U v r).sigma fun V => splits (S \ V) U h d

theorem doubleMem {S U V H : Finset (Fin n)} (a : V ⊆ S) (b : H ⊆ S \ V) :
    (⟨V,H⟩ : Σ _ : Finset (Fin n), Finset (Fin n)) ∈
      doubleSplit S U V.card H.card (V ∩ U).card (H ∩ U).card :=
  mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a,rfl⟩,rfl⟩,
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨b,rfl⟩,rfl⟩⟩

def residual (S U V H : Finset (Fin n)) :=
  factor ((S \ V) \ H).card (((S \ V) \ H) ∩ U).card

theorem doubleSum (S U : Finset (Fin n)) (v h r d : ℕ) (A : ℚ) (nn : 0 ≤ A) :
    (∑ z ∈ doubleSplit S U v h r d, factor v r * factor h d * residual S U z.1 z.2 * A) ≤
      factor S.card (S ∩ U).card * A := by
  rw [doubleSplit,sum_sigma]
  apply sumSplits _ _ _ _ _ _ nn
  intro V hv
  obtain ⟨_,_,_,_,eq,marked⟩ := splitSizes hv
  rw [←eq,←marked,mul_assoc (factor v r) _ A,mul_left_comm (factor v r) _ A]
  apply sumSplits _ _ _ _ _ _ (mul_nonneg (factorNN ..) nn)
  intro H hh
  obtain ⟨_,_,_,_,e,m⟩ := splitSizes hh
  simp only [residual]
  rw [e,m]
  exact le_of_eq (by ring)

#print axioms doubleSum
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
