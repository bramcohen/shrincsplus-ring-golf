import Alias29ContactsPairChannels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 11800

def poly (L R : ℕ) (f : ℕ → ℕ) := ∑ s ∈ range L, f s * R^s

theorem polyExtract {L R : ℕ} {f : ℕ → ℕ} (h : poly L 1 f < R)
    {s : ℕ} (hs : s<L) : unpack R (poly L R f) s = f s := by
  refine extract R (Nat.zero_le _ |>.trans_lt h) L f ?_ s hs
  intro j hj
  simp only [poly,one_pow,mul_one] at h
  exact lt_of_le_of_lt (single_le_sum (f:=f) (fun i _ => Nat.zero_le _) (mem_range.mpr hj)) h

theorem polyPack {S : Type} [Fintype S] (L R : ℕ) (f g : S → ℕ) (h : ∀ i,g i<L) :
    poly L R (atDegree f g) = pack R f g := by
  have all : ∀ s ∈ univ, g s ∈ range L := fun s _ => mem_range.mpr (h s)
  rw [pack,← sum_fiberwise_of_maps_to all,poly]
  apply sum_congr rfl
  intro j _
  rw [atDegree,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (d : Mask)
def evalAt (coarse : Bool) (R : ℕ) :=
  if coarse then freeCode u b k n m v R else natCode u b k n m v d R

theorem polyUnit (R : ℕ) :
    poly (populationSize k n+1) R (unitCoeff u b k n m v d) = natCode u b k n m v d R := by
  rw [packedWhole,←polyPack _ _ _ _ (indexBound u b k n m)]
  apply sum_congr rfl
  intro s hs
  rw [recoverWhole _ _ _ _ _ _ _ _ (mem_range.mp hs)]

theorem polyCoeff (coarse : Bool) (R : ℕ) :
    poly (populationSize k n+1) R (coefficient u b k n m d coarse v) =
      evalAt u b k n m v d coarse R := by
  cases coarse
  · exact polyUnit u b k n m v d R
  simp only [evalAt,if_true]
  rw [←natTotal]
  simp only [←polyUnit,poly]
  rw [sum_comm (s:=(univ : Finset Mask))]
  apply sum_congr rfl
  intro s hs
  rw [coefficient,if_pos rfl,coveredFull _ _ _ _ _ _ _ (mem_range.mp hs),sum_mul]

theorem coeffThin (coarse : Bool) (s : ℕ) (h : s<populationSize k n+1) :
    coefficient u b k n m d coarse true s ≤ coefficient u b k n m d coarse false s := by
  cases coarse
  · exact thinSmaller u b k n m d s h
  simp only [coefficient,if_true]
  rw [coveredFull _ _ _ _ _ _ _ h, coveredFull _ _ _ _ _ _ _ h]
  exact sum_le_sum fun a _ => thinSmaller u b k n m a s h
#print axioms polyCoeff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
