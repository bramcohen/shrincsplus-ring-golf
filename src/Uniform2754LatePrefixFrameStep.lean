import Uniform2754LatePrefixFrameCover
import Uniform2754LatePrefixPayLaw
import Uniform2754LatePrefixDistribution

/-! Sum the representative bounds and discharge the one-step
obligation of the frame induction. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

theorem children_sum (sound : SoundTrace k q) (hj : j < 44) (le : t ≤ j)
    (ok : Coherent k q t u) (z : Stable k q t u μ p D)
    (hw : w.hit q t u) (ids : Listed k t u μ l r w)
    (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    ((children k q t u μ p D l w).map fun a => Frame.allowance a f).sum ≤
      Frame.allowance u (step rankPrice (rowFor k n j) t f) := by
  rw [children,List.map_map]
  refine le_trans ?_ (charge_sum z hw ok.1.1 (by omega) ids f nn)
  apply reps_le _ _ _ _ (chargeChoice_nn ok.1.1 k t μ l w f nn)
  intro a b h
  obtain ⟨hb,rfl⟩ := h
  have same := z.same w b hw hb
  have prev := (z.localFacts w hw).fixed.last _ hb.2.1
  unfold chargeChoice
  rw [same.center,same.dates,←prev]
  exact child_pay z hb (sound b hb.1) hj le l f nn

theorem frame_step (sound : SoundTrace k q) (hj : j < 44)
    (le : t ≤ j) (ok : Coherent k q t u) :
    ∃ L : List (Frame n j), (∀ a ∈ L, Coherent k q (t+1) a) ∧
    (∀ x y b, 0 < q b x y → Frame.holds t u x y b →
      ∃ a ∈ L, Frame.holds (t+1) a x y b) ∧
    ∀ f : State → ℚ, (∀ z, 0 ≤ f z) →
      (L.map fun a => Frame.allowance a f).sum ≤
        Frame.allowance u (step rankPrice (rowFor k n j) t f) := by
  by_cases alive : ∃ w : Sample n j, w.hit q t u
  · obtain ⟨w,hw⟩ := alive
    obtain ⟨μ,p,D,z⟩ := ok.1.2
    obtain ⟨l,r,tracks⟩ := (z.localFacts w hw).core.rank.registered
    have ids : Listed k t u μ l r w := tracks
    exact ⟨_,children_valid sound hj le ok z hw ids,
      fun x y b pos hold => children_cover (v:=⟨x,y,b⟩) sound le z hw l ⟨pos,hold⟩,
      children_sum sound hj le ok z hw ids⟩
  · refine ⟨[],by simp,?_,?_⟩
    · intro x y b pos hold
      exact (alive ⟨⟨x,y,b⟩,pos,hold⟩).elim
    · intro f nn
      rw [List.map_nil,List.sum_nil]
      exact mul_nonneg (mul_nonneg (probNN _) (probNN _))
        (mul_nonneg ok.1.1 (step_nn _ _ _ f nn _))

#print axioms frame_step
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
