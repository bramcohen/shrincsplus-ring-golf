import Uniform2754HighSourceOrderedEventOrdWindowBoundary

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable (k : Fin 3) {n : ℕ} (b : Fin 11)

theorem exit_plain (R : Rule) (V : ℕ → ℕ → ℚ) (G : Population n → ℚ)
    (hc : PriceOK k b n R (V b.val) (V (b.val+1)))
    (h : exitChecks k n V (b.val+1) G) :
    exitChecks k n V b.val (fun w => charge k b w R * G w) := by
  intro z
  rw [joint_exit]
  apply (exit_weighted k b R V G (fun i => (hc.valid.fees i).1) h z).trans
  have ht := local_price k b z (R.plan (V (b.val+1))) hc.valid
  have he : evaluate k b (R.plan (V (b.val+1))) (n := n) =
      fun w => charge k b w R * V (b.val+1) (clipped k (4*(b.val+1)) w) :=
    funext fun w => exit_pay k b w R _
  rw [he] at ht
  apply ht.trans
  rw [weight_const,weight_const,price_clip]
  exact mul_le_mul_of_nonneg_left
    (hc.rows _ (min_le_left _ _) ((min_le_right _ _).trans (count_le k _ z))) (probNN _)

#print axioms exit_plain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
