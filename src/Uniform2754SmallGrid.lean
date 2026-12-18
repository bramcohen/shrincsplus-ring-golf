import Uniform2754SmallPlane
import Uniform2754ChainBinsPlane
import Uniform2754ChainBinsSigned
import Uniform2754ChainBinsBound
namespace Uniform2754.Small.Packed.Dense
open Finset Short2755.Primary.RootGame.Alias29
open Reentry.ChainBins Reentry.ChainBins.Spill _root_.Alias29.Transform
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem grid (r : ℕ) (f : ChainMask.Quad → ℤ) :
    (∑ t ∈ box (ChainMask.top r), f t) =
      ∑ x ∈ range (r+2), ∑ y ∈ range (r+2), ∑ z ∈ range (r+2), ∑ w ∈ range (r+2),
        f (Paths.tuple4 x y z w) := by
  let S := range (r+2)
  let L := S ×ˢ (S ×ˢ (S ×ˢ S))
  let g := fun t : ℕ × ℕ × ℕ × ℕ => Paths.tuple4 t.1 t.2.1 t.2.2.1 t.2.2.2
  have aux : (∑ t ∈ L, f (g t)) = ∑ t ∈ box (ChainMask.top r), f t := by
    apply sum_bij (fun t _ => g t)
    · rintro ⟨x,y,z,w⟩ h
      simp only [L,S,mem_product,mem_range] at h
      rw [inside]
      intro i
      fin_cases i <;> change _ ≤ r+1
      · exact Nat.le_of_lt_succ h.1
      · exact Nat.le_of_lt_succ h.2.1
      · exact Nat.le_of_lt_succ h.2.2.1
      · exact Nat.le_of_lt_succ h.2.2.2
    · rintro ⟨x,y,z,w⟩ _ ⟨x',y',z',w'⟩ _ e
      exact Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1) (Prod.ext (congrFun e 2) (congrFun e 3)))
    · intro t ht
      rw [inside] at ht
      refine ⟨(t 0,t 1,t 2,t 3),?_,?_⟩
      · simp only [L,S,mem_product,mem_range]
        exact ⟨Nat.lt_succ_of_le (ht 0),Nat.lt_succ_of_le (ht 1),
          Nat.lt_succ_of_le (ht 2),Nat.lt_succ_of_le (ht 3)⟩
      · funext i; fin_cases i <;> rfl
    · intros; rfl
  simpa only [L,S,g,sum_product] using aux.symm

def side (s : ℕ) := Paths.cap (rowBlock s)+2

theorem plane_eq {s : ℕ} {p : Plane} (ok : checkedPlane s p = true) (k m : ℕ) :
    Spill.signed (rowWidth s) (rowBlock s) k m (2^256) = evalPlane (side s) k m p := by
  rw [Spill.signed,grid]
  simp only [evalPlane,isum_eq,side]
  apply sum_congr rfl; intro x hx
  apply sum_congr rfl; intro y hy
  apply sum_congr rfl; intro z hz
  apply sum_congr rfl; intro w hw
  exact (correct (agreePlane ok x y z w (mem_range.mp hx) (mem_range.mp hy)
    (mem_range.mp hz) (mem_range.mp hw)) k m).symm

theorem histogram {s k m : ℕ} {p : Plane} (ok : checkedPlane s p = true)
    (paid : replay s (side s) p k = true) (hk : k+m≤8) (i : ℕ) (hi : i ≤ k+m) :
    template s k m i = Series.low s k m i := by
  apply recover paid hk (fun j _ => templateBound s k m j hk) _ i hi
  simp only [Profile.R,Nat.cast_pow,Nat.cast_ofNat]
  exact (templateSigned s k m).trans (plane_eq ok k m)

#print axioms histogram
end
end Uniform2754.Small.Packed.Dense
