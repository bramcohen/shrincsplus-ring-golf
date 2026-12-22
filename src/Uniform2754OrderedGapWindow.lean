import Uniform2754ChainRepairGapClipEstimate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n u b : ℕ} {g : Fin n → Status} {p : Pick (Fin n)} {w : Window}

def recentCount (w : Window) := w.k+w.x+w.y+w.z

theorem recent_step (n A i : ℕ) (m : Mask) (hi : i ≤ A) (w : Window) :
    recentCount (projectedWindow w n A i m) ≤ A+w.x+w.y := by
  simp only [recentCount,projectedWindow]
  omega

theorem row_clip (h : weight g u b p ≠ 0) (r : Describes b g w)
    (i j : Bool) (F : Scalar) (L : ℕ → ℚ) (mono : Monotone L)
    (le : ∀ i j w, F i j w ≤ L (min n (recentCount w))) (f : Bits 4) :
    wholeRow u b n w i j F f (load p) =
    wholeRow u b n w i j (fun a d s =>
      min (F a d s) (L (min n (recentCount w+(load p false+load p true))))) f (load p) := by
  let A := w.k + load p false + load p true
  let D := L (min n (recentCount w+(load p false+load p true)))
  refine sum_congr rfl fun d _ => ?_
  let m := needMask i d
  let V := fun z => F (pending d) (paid j d) (projectedWindow w n A z m)
  have e := wholeRead (m:=m) (f:=stencil b f) d V r h
  have e' := wholeRead (m:=m) (f:=stencil b f) d (fun z => min (V z) D) r h
  rw [Fintype.card_fin] at e e'
  change readPrice _ _ (matrixPower _ _ _ _ _ m _ _ _) V / discount m / _ =
    readPrice _ _ (matrixPower _ _ _ _ _ m _ _ _) (fun z => min (V z) D) / discount m / _
  rw [←e,←e']
  congr 1
  refine sum_congr rfl fun l _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  dsimp only
  split
  · rename_i eq
    have bound : stays (picked y) ≤ A := by
      have idle : ∀ t, (picked y t).shape = .dark → (g t).live = false :=
        fun t => noIdle (y:=picked y t) (s:=g t) (u:=u) (f:=stencil b f)
          (l:=role l t) (List.get_mem ..)
      have sub : stays (picked y) ≤ (engaged (picked y)).card :=
        card_le_card (fun _ hm => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2.1⟩)
      rw [moveCount r.reach.1 idle,r.k,←eq] at sub
      exact sub
    have price : V (stays (picked y)) ≤ D := by
      refine (le _ _ _).trans (mono (min_le_min le_rfl ?_))
      refine (recent_step n _ _ m bound w).trans ?_
      unfold A recentCount
      omega
    rw [min_eq_left price]
  rfl

#print axioms row_clip
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
