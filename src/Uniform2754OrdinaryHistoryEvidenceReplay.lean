import Uniform2754OrdinaryHistoryWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 18000

section
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}

def verifiedSuffix (d : Fin 4) (w : Path) (m : Paired.Mask) (a : H → Path) :=
  if Test d w a (fun i => i ∈ m) then avg (later 7 d w a) else 0

theorem verifiedNN (d : Fin 4) (w : Path) (m : Paired.Mask) (a : H → Path) :
    0 ≤ verifiedSuffix d w m a := by
  unfold verifiedSuffix
  split
  · exact div_nonneg (sum_nonneg fun _ _ => laterPos ..) (Nat.cast_nonneg _)
  exact le_rfl

def maskedFee (d : Fin 4) (w : Path) : Cut.Fee H :=
  fun i a => ∑ m ∈ Partial.missing d,avg (realWord w 7 (Partial.due i d m)
    m (verifiedSuffix d w m) a)

theorem maskedBound (d : Fin 4) (w : Path) (i : Bool) (a : H → Path) :
    avg (maskedTail d w i a) ≤ maskedFee d w i a := by
  let V (m : Paired.Mask) (r : Ranks H) :=
    if Test d w a (fun j => j ∈ m) then later 7 d w a r else 0
  have nn (m r) : 0 ≤ V m r := by unfold V;split;exact laterPos ..;exact le_rfl
  let f (y : Row H 7) (r : Ranks H) (m : Paired.Mask) :=
    if Duties w 28 (Partial.due i d m) a then
      Masks.ind (digitMask a w 7 m y.1 y.2) * V m r else 0
  have lo (y r m) : 0 ≤ f y r m := by
    unfold f Masks.ind;split_ifs <;> simp [nn]
  have sel (y r) : maskedTail d w i a (put 7 y r) ≤ ∑ m ∈ Partial.missing d, f y r m := by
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
  have e : avg (V m) = verifiedSuffix d w m a := by
    unfold V verifiedSuffix
    by_cases he : Test d w a (fun j => j ∈ m) <;> simp [he,avg]
  unfold f
  rw [realWord]
  split
  · simp_rw [avgTimes,avgRight,e]
    exact le_rfl
  simp [avg]

theorem maskedResidual (d : Fin 4) (w : Path) :
    Cut.Residual 7 (maskedTail (H:=H) d w) (maskedFee d w) where
  positive i a r := by
    unfold maskedTail
    split
    · exact (Partial.residual 7 d w).positive i a r
    exact le_rfl
  unchanged j h i a y r := by
    have e : deficit a w (put j y r) 28 = deficit a w r 28 :=
      funext fun t => propext (not_congr (unchanged _ _ j y r _ (by omega) (by omega)))
    simp only [maskedTail,e,(Partial.residual 7 d w).unchanged j h i a y r]
  bound i a := maskedBound d w i a
end

variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}

abbrev Strategy (H : Type) := Paired.Mask → Amount H
def maskedExit (u : ℕ) (d : Fin 4) (V : Strategy H) (x : Bits 4) : Cut.Bill H :=
  fun i g => max 0 (∑ m ∈ Partial.missing d,
    jointSum g u 7 (stencil (7:Fin 11).val x) (Partial.due i d m) defer
      (afterCost 7 m (V m) g) / (radix 7:ℚ)^Fintype.card H)

def maskedRaw (u : ℕ) (d : Fin 4) (V : Strategy H) :=
  Paired.normalized u false (earlyRows u 7 (maskedExit u d V))

variable (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n))
theorem maskedOffer (b : Core k) (nn : ∀ m g r,0 ≤ V m g r)
    (next : ∀ m,Bridge (routeOf k) Prod.fst (routeOf k b) 7 defer
      (verifiedSuffix d (routeOf k b) m) (V m)) :
    Cut.Offer k b 7 (maskedFee d (routeOf k b))
      (maskedExit (Event.width k) d V ((takeChanges (b.2,false)).1 7)) where
  low := by
    intro i a
    unfold maskedFee
    apply sum_nonneg
    intro m _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro y _
    rw [realWord]
    split
    · exact mul_nonneg (nonnegAvg _) (verifiedNN ..)
    exact le_rfl
  high _ _ := le_max_left _ _
  transfer := by
    intro i S M g hp old
    have hu := widthOK k
    have hw : ((routeOf k b).site 0).val < Event.width k := b.1.isLt
    have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
    simp only [maskedFee,maskedExit,corrected]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun j _ => nz j))
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro m hm
    exact maskStep hu hw 7 m (Partial.due i d m) defer safeDefer
      (verifiedNN d (routeOf k b) m) (nn m) (next m) S M g hp old

theorem maskedReplay (nn : ∀ m g r,0 ≤ V m g r)
    (next : ∀ b : Core k,∀ m,Bridge (routeOf k) Prod.fst (routeOf k b) 7 defer
      (verifiedSuffix d (routeOf k b) m) (V m)) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
      maskedRaw (Event.width k) d V := by
  refine Cut.assemble k n 7 (28+d.val) (by omega) (by omega) _ (fun _ _ e => e)
    (maskedPoint k d) (fun b => maskedResidual d (routeOf k b))
    (fun b => maskedOffer k n d V b nn (next b)) ?_
    (table (Event.width k) 7 (maskedExit (Event.width k) d V))
  intro b bit i g _
  simp only [maskedExit,corrected,le_refl]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
