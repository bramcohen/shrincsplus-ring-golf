import Uniform2754OrdinaryHistoryMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}

def verifiedSuffix (q z : ℕ) (d : Fin 4) (w : Path) (m : Paired.Mask) (a : H → Path) :=
  if permits a w 28 q z (fun i => i ∈ m) then avg (later 7 d w a) else 0

theorem verifiedNN (q z : ℕ) (d : Fin 4) (w : Path) (m : Paired.Mask) (a : H → Path) :
    0 ≤ verifiedSuffix q z d w m a := by
  unfold verifiedSuffix
  split
  · exact div_nonneg (sum_nonneg fun _ _ => laterPos ..) (Nat.cast_nonneg _)
  exact le_rfl

def maskedFee (q z : ℕ) (d : Fin 4) (w : Path) : Cut.Fee H :=
  fun i a => ∑ m ∈ Partial.missing d,avg (realWord w 7 (Partial.due i d m)
    m (verifiedSuffix q z d w m) a)

theorem maskedBound (q z : ℕ) (d : Fin 4) (w : Path) (i : Bool) (a : H → Path) :
    avg (maskedTail q z d w i a) ≤ maskedFee q z d w i a := by
  let V (m : Paired.Mask) (r : Ranks H) :=
    if permits a w 28 q z (fun j => j ∈ m) then later 7 d w a r else 0
  have nn (m r) : 0 ≤ V m r := by unfold V;split;exact laterPos ..;exact le_rfl
  let f (y : Row H 7) (r : Ranks H) (m : Paired.Mask) :=
    if Duties w 28 (Partial.due i d m) a then
      Masks.ind (digitMask a w 7 m y.1 y.2) * V m r else 0
  have lo (y r m) : 0 ≤ f y r m := by
    unfold f Masks.ind;split_ifs <;> simp [nn]
  have sel (y r) : maskedTail q z d w i a (put 7 y r) ≤ ∑ m ∈ Partial.missing d, f y r m := by
    unfold maskedTail
    split
    · rename_i testOK
      unfold Partial.tail
      split
      · rename_i need
        obtain ⟨m,hm,h,g⟩ := Partial.choose 7 d i w a y r need
        have eq : deficit a w (put 7 y r) 28 = fun j => j ∈ m := by
          have v := (stripMask a w m 7 (put 7 y r).1 (put 7 y r).2).mpr
            (by simpa only [put,Function.update_self] using g)
          exact funext fun j => propext ((not_congr (v j)).trans not_not)
        unfold Wide.test at testOK
        rw [eq] at testOK
        refine le_trans ?_ (single_le_sum (f:=f y r) (fun j _ => lo y r j)
          (mem_filter.mpr ⟨mem_univ _,hm⟩))
        change Duties w 28 (Partial.due i d m) a at h
        change digitMask a w 7 m y.1 y.2 at g
        unfold f V
        rw [if_pos h,Masks.ind,if_pos g,one_mul,if_pos testOK,laterSame 7 d w a r 7 le_rfl y]
      exact sum_nonneg (fun j _ => lo y r j)
    exact sum_nonneg (fun j _ => lo y r j)
  rw [Paired.expand 7]
  refine le_trans (avgMono fun y => avgMono (sel y)) ?_
  simp_rw [avgOn]
  unfold maskedFee
  apply sum_le_sum
  intro m _
  rw [avgProd]
  apply avgMono
  intro y
  have e : avg (V m) = verifiedSuffix q z d w m a := by
    unfold V verifiedSuffix
    by_cases he : permits a w 28 q z (fun j => j ∈ m) <;> simp [he,avg]
  unfold f
  rw [realWord]
  split
  · simp_rw [avgTimes,avgRight,e]
    exact le_rfl
  simp [avg]

theorem maskedResidual (q z : ℕ) (d : Fin 4) (w : Path) :
    Cut.Residual 7 (maskedTail (H:=H) q z d w) (maskedFee q z d w) where
  positive i a r := by
    unfold maskedTail
    split
    · exact (Partial.residual 7 d w).positive i a r
    exact le_rfl
  unchanged j h i a y r := by
    have e : deficit a w (put j y r) 28 = deficit a w r 28 :=
      funext fun t => propext (not_congr (unchanged _ _ j y r _ (by omega) (by omega)))
    simp only [maskedTail,Wide.test,e,(Partial.residual 7 d w).unchanged j h i a y r]
    rfl
  bound i a := maskedBound q z d w i a

#print axioms maskedResidual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
