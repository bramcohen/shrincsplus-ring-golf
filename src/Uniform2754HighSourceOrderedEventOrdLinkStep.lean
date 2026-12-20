import Uniform2754HighSourceOrderedEventOrdLinkKnown

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11) {n : ℕ}

theorem weight_all {X : Type} [Fintype X] (F : X → ℚ) :
    weight (fun _ => True) F = avg F := by
  unfold weight
  apply congrArg avg
  funext y
  exact if_pos trivial

/-- Weight a block inequality by any nonnegative factor known at entry. -/
theorem block_step (A : Population n → ℚ) (P : Population n → Plan)
    (ha : knownAt k b A) (hn : ∀ z, 0 ≤ A z) (hP : knownAt k b P)
    (hp : ∀ z, (P z).Valid n) :
    avg (fun z => A z * evaluate k b (P z) z) ≤
      avg (fun z => A z * (P z).price k b n (atCount k (4*b.val) z)) := by
  let F := fun z => A z * evaluate k b (P z) z
  let G := fun z => A z * (P z).price k b n (atCount k (4*b.val) z)
  suffices weight (fun _ => True) F ≤ weight (fun _ => True) G by
    rw [weight_all,weight_all] at this
    exact this
  apply weighted_parts _ (jointKey k b)
  intro z _
  have he : (fun w => True ∧ jointKey k b w = jointKey k b z) = jointCell k b z := by
    funext w
    simp only [true_and,jointKey_eq]
  rw [he]
  have lf : weight (jointCell k b z) F =
      A z * weight (jointCell k b z) (evaluate k b (P z)) := by
    rw [←weight_mul]
    apply cell_congr
    intro w hw
    simp only [F,ha z w hw,hP z w hw]
  have lg : weight (jointCell k b z) G =
      A z * weight (jointCell k b z)
        (fun _ => (P z).price k b n (atCount k (4*b.val) z)) := by
    rw [←weight_mul]
    apply cell_congr
    intro w hw
    simp only [G,ha z w hw,hP z w hw,entry_known k b z w hw]
  rw [lf,lg]
  exact mul_le_mul_of_nonneg_left (local_price k b z (P z) (hp z)) (hn z)

#print axioms block_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
