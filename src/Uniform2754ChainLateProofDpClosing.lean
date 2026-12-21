import Uniform2754ChainLateProofTraceMasks

/-! A rank price is paid exactly once, at the end of its block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Contacts Finset Reentry.Paired Paths Alive.RankMask
open scoped Classical
noncomputable section
variable {n j : ℕ}

def blockCost (j : ℕ) (A : ℕ → Finset (Fin n)) (b : Fin 11) :=
  Alive.RankMask.price (digitTest b.val) (helperMask A b) (requiredDates A j b) (lastDateMask j b)

def closeCost (j : ℕ) (A : ℕ → Finset (Fin n)) (t : ℕ) :=
  if h : t/4 < 11 then
    if t%4 = 3 ∨ t = j then blockCost j A ⟨t/4,h⟩ else 1
  else 1

theorem block_unused (A : ℕ → Finset (Fin n)) (b : Fin 11) (late : j < 4*b.val) :
    blockCost j A b = 1 := by
  have hr : requiredDates A j b = ∅ := by
    ext d
    simp [requiredDates,localDates,show ¬4*b.val + d.val < j by omega]
  have ht : lastDateMask j b = ∅ := by
    ext d
    simp [lastDateMask,localDates,show 4*b.val + d.val ≠ j by omega]
  let : Nonempty (Fin (Paths.radix b.val)) := ⟨⟨0,(Paths.limits b.val).1⟩⟩
  rw [blockCost,hr,ht,price_eq]
  simp [accepts,probability,Masks.ind,avgConst]

theorem close_product (A : ℕ → Finset (Fin n)) (hj : j < 44) :
    (∏ t ∈ range (j+1), closeCost j A t) = ∏ b, blockCost j A b := by
  let T := (range (j+1)).filter fun t => t%4 = 3 ∨ t = j
  let B := univ.filter fun b : Fin 11 => 4*b.val ≤ j
  have limit (t : ℕ) (h : t ∈ T) : t/4 < 11 := by
    have := mem_range.mp (mem_filter.mp h).1
    omega
  calc
    _ = ∏ t ∈ T, closeCost j A t := by
      symm
      apply prod_subset (filter_subset _ _)
      intro t ht out
      have ne : ¬(t%4 = 3 ∨ t = j) := fun e => out (mem_filter.mpr ⟨ht,e⟩)
      simp [closeCost,ne]
    _ = ∏ b ∈ B, blockCost j A b := by
      apply prod_bij (fun t h => (⟨t/4,limit t h⟩ : Fin 11))
      · intro t h
        have := mem_range.mp (mem_filter.mp h).1
        exact mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩
      · intro s hs t ht e
        simp only [T,mem_filter,mem_range] at hs ht
        have eq : s/4 = t/4 := congrArg Fin.val e
        omega
      · intro b hb
        have := (mem_filter.mp hb).2
        refine ⟨min j (4*b.val+3),?_,Fin.ext ?_⟩
        · simp only [T,mem_filter,mem_range]
          omega
        · dsimp
          omega
      · intro t ht
        simp [closeCost,limit t ht,(mem_filter.mp ht).2]
    _ = _ := by
      apply prod_subset (filter_subset _ _)
      intro b hb out
      exact block_unused A b (lt_of_not_ge fun le => out (mem_filter.mpr ⟨hb,le⟩))

#print axioms close_product
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
