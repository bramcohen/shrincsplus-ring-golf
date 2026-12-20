import Uniform2754HighSourceOrderedEventOrdActualLog

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop)

def weight {X : Type} [Fintype X] (H : X → Prop) (f : X → ℚ) := avg (fun y => if H y then f y else 0)

def logKey (t : ℕ) (y : Ticket) :=
  ((fun d : Fin t => decide (resolves k x y d.val)),
   (fun d : Fin (t+1) => decide (onS k x y d.val)))

theorem key_iff (t : ℕ) (y z : Ticket) :
    H y ∧ logKey k x t y = logKey k x t z ↔ sameLog k x H z t y := by
  unfold logKey sameLog
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨hy,ha,hb⟩
    refine ⟨hy,?_,?_⟩
    · intro d hd
      simpa using congrFun ha ⟨d,hd⟩
    intro d hd
    simpa using congrFun hb ⟨d,Nat.lt_succ_of_le hd⟩
  rintro ⟨hy,ha,hb⟩
  refine ⟨hy,?_,?_⟩
  · funext d
    simp only [ha d.val d.isLt]
  funext d
  simp only [hb d.val (Nat.le_of_lt_succ d.isLt)]

theorem weighted_parts {X : Type} [Fintype X] (H : X → Prop) {I : Type} [DecidableEq I] (key : X → I) (F G : X → ℚ)
    (h : ∀ z, H z → weight (fun y => H y ∧ key y = key z) F ≤
      weight (fun y => H y ∧ key y = key z) G) :
    weight H F ≤ weight H G := by
  let R : (X → Prop) → Finset X := fun P => univ.filter P
  let S := R H
  have hu : ∀ y ∈ S, key y ∈ S.image key := fun y hy => mem_image.mpr ⟨y,hy,rfl⟩
  have e : ∀ P : X → Prop, ∀ f : X → ℚ,
      weight P f = (∑ y ∈ R P, f y) / Fintype.card X := by
    intro P f
    unfold R
    rw [weight,avg,sum_filter]
  rw [e,e,←sum_fiberwise_of_maps_to hu F,←sum_fiberwise_of_maps_to hu G,
    Finset.sum_div,Finset.sum_div]
  apply sum_le_sum
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  let P : X → Prop := fun y => H y ∧ key y = key z
  have he : S.filter (fun y => key y = key z) = R P := by
    ext y
    simp only [P,S,R,mem_filter,mem_univ,true_and]
  rw [he,←e P F,←e P G]
  exact h z (by simpa [S,R] using hz)

theorem log_sum {t : ℕ} (F G : Ticket → ℚ)
    (h : ∀ z, H z → weight (sameLog k x H z t) F ≤ weight (sameLog k x H z t) G) :
    weight H F ≤ weight H G := by
  apply weighted_parts H (logKey k x t)
  intro z hz
  have e : (fun y => H y ∧ logKey k x t y = logKey k x t z) = sameLog k x H z t :=
    funext fun y => propext (key_iff k x H t y z)
  rw [e]
  exact h z hz

#print axioms log_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
