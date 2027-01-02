import Uniform2754ChainPrefixProofNative
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest

theorem withoutRanks (b : Fin 11) (c u : ℕ) (f : Bits 4) (V : (Fin n → Status) → ℚ)
    (e : Bool) (g : Fin n → Status) :
    Native.menuFee b c u f V e g =
      ∑ v : Routes u b.val f g e, Masks.ind (fits c v.1) *
        (maskFee b c u g (picked v.2.2) * digitCost b c v.1 (picked v.2.2) *
          V (afterwards b.val g mark4 (picked v.2.2))) := by
  simp only [Native.menuFee,←averageTest,avg,sum_filter]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun v _ => ?_
  simp only [maskFee,Masks.ind,eligible]
  by_cases h : fits c v.1 <;> by_cases m : ∀ j,admits c (picked v.2.2 j) <;>
    simp [h,m,←sum_filter] <;> ring

variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {m : Mask} {l : Labeling m (Fin n)}

theorem updatedWindow {w : Window} (h : Tracks b.val g w) (x : Choices g u b.val f (role l))
    (e : weight g u b.val (pickBand g (picked x)) ≠ 0) :
    let p := pickBand g (picked x)
    let a := w.k + load p false + load p true
    let y := Single.updated b.val g (picked x)
    let v := projectedWindow w n a (stays (picked x)) m
    (atAge (b.val+1) y 0).card = v.k ∧
    (atAge (b.val+1) y 1).card = v.x ∧
    (atAge (b.val+1) y 2).card = v.y ∧
    (atAge (b.val+1) y 3).card ≤ v.z ∧
    coveredBy (b.val+1) y 1 v.tx ∧ coveredBy (b.val+1) y 2 v.ty := by
  have flow : Flow b.val u g (picked x) :=
    ⟨h.reach.1,e,fun t => noIdle (y:=picked x t) (s:=g t) (u:=u) (f:=f)
      (l:=role l t) (List.get_mem ..),onlyFour x⟩
  have v := Mixed.shiftWindow flow h
  rw [moveCount h.reach.1 flow.idle,h.k,Fintype.card_fin] at v
  dsimp only
  refine ⟨?_,?_,?_,?_,Single.freshBadge flow (actualFour x),
    Single.untouchedTag flow (by decide) (by decide) h.tx⟩
  · rw [Single.updatedAge flow,←Mixed.updatedAge flow];exact v.k
  · rw [Single.updatedAge flow,←Mixed.updatedAge flow];exact v.x
  · rw [Single.updatedAge flow,←Mixed.updatedAge flow];exact v.y
  · rw [Single.updatedAge flow,←Mixed.updatedAge flow];exact v.z

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}

abbrev Pay := Mask → ℕ → ℕ → ℚ

def Dominates (b : Fin 11) (u : ℕ) (w : Window) (V : (Fin n → Status) → ℚ) (Y : Pay) :=
  ∀ (g : Fin n → Status), Tracks b.val g w →
    ∀ (f : Bits 4) (m : Mask) (l : Labeling m (Fin n)) (x : Choices g u b.val f (role l)),
      weight g u b.val (pickBand g (picked x)) ≠ 0 →
      V (afterwards b.val g mark4 (picked x)) ≤
        Y m (engaged (picked x)).card (stays (picked x))

def direct (b : Fin 11) (c u : ℕ) (f : Bits 4) (e : Bool) (g : Fin n → Status) (Y : Pay) :=
  ∑ d : Mask, Masks.ind (fits c d) *
    ∑ l : Labeling (needMask e d) (Fin n), ∑ x : Choices g u b.val f (role l),
      maskFee b c u g (picked x) * digitCost b c d (picked x) *
        Y (needMask e d) (engaged (picked x)).card (stays (picked x))

theorem bound {V : (Fin n → Status) → ℚ} {Y : Pay} (h : Tracks b.val g w)
    (y : Dominates b u w V Y) (c : ℕ) (e : Bool) (f : Bits 4) :
    Native.menuFee b c u f V e g ≤ direct b c u f e g Y := by
  rw [withoutRanks,direct,Fintype.sum_sigma]
  apply sum_le_sum
  intro d _
  rw [Fintype.sum_sigma,mul_sum]
  apply sum_le_sum
  intro l _
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  dsimp only
  by_cases nz : weight g u b.val (pickBand g (picked x)) = 0
  · have v := Single.separate x c (pickBand g (picked x))
    rw [nz,zero_mul,if_pos rfl] at v
    have ne : discount (needMask e d) ≠ 0 := by unfold discount;split <;> norm_num
    have z := (mul_eq_zero.mp v.symm).resolve_right ne
    simp [z]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (y g h f _ l x nz) ?_) ?_
  · apply mul_nonneg
    · exact mul_nonneg (branchPos ..) (by unfold Masks.ind;split <;> norm_num)
    rw [←averageTest]
    exact nonnegAvg _
  unfold Masks.ind
  split <;> norm_num

end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
