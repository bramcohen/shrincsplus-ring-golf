import Uniform2754IncompleteWaveBlock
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
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec foldVal)
open _root_.Uniform2754.IncompleteRows (blocks)

def entryState (I J : ℕ) (p : ℕ × ℕ) : Cut :=
  ⟨p.1,I-p.1,J-p.2,p.2,0⟩

def exactFold (B : ℕ) : Vec Cut ℚ≥0 :=
  foldVal (fun b => kernel (blocks b)) (chain B)
    (seed _root_.Uniform2754.IncompleteSeedForm.virt)

def slice (T : Vec Cut ℚ≥0) (I J : ℕ) :=
  ∑ k ∈ range (I+1), ∑ y ∈ range (J+1),
    (k.factorial : ℚ≥0)⁻¹ * T (entryState I J (k,y))

theorem sliceLe (B I J : ℕ) (small : I+J ≤ 28) :
    slice (exactFold B) I J ≤ mass B I J := by
  let A := range (I+1) ×ˢ range (J+1)
  have inj : Set.InjOn (entryState I J) A := by
    intro p _ q _ e
    exact Prod.ext (congrArg Cut.k e) (congrArg Cut.c e)
  have sub : A.image (entryState I J) ⊆ states 29 := by
    intro z m
    obtain ⟨⟨k,y⟩,h,rfl⟩ := mem_image.mp m
    simp only [A,mem_product,mem_range] at h
    exact mem_image.mpr ⟨(k,I-k,J-y,y,0),by simp only [mem_product,mem_range]; omega,rfl⟩
  unfold mass slice
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => zero_le))
  rw [sum_image inj]
  unfold A
  rw [sum_product]
  refine sum_le_sum fun k hk => sum_le_sum fun y hy => ?_
  simp only [mem_range] at hk hy
  rw [if_pos]
  · exact le_rfl
  · simp only [entryState]; omega

#print axioms sliceLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
