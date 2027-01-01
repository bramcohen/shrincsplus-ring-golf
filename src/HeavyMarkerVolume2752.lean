import HeavyMarkerProject2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target.Owners Meeting.Projection GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (l : Timeline) (f : Setting) (b : Fin 11 → Read.Word)

open _root_.Uniform2752.Heavy.Middle.Contact (charge)
variable (v : Data) (k : Fin 3)

theorem local_volume (z : Fin 11) (h : compulsory (f z) ≤ (l z).count.val)
    (x : History l f) :
    Meeting.share (b z) (x z).2 / (radix z.val : ℚ)^Fintype.card (Targets l f z) /
      (((l z).count.val - compulsory (f z)).factorial : ℚ) =
    2^Meeting.readTotal (b z) (x z).2 * (plan v k l f z).volume := by
  have cf : (f z).isSome.toNat = compulsory (f z) := by cases f z <;> rfl
  have size : Fintype.card (Lane (l z) (f z)) = (l z).fromState.1.val + (l z).count.val :=
    positions_card _ _ _ h
  have card : Fintype.card (Targets l f z) = (l z).fromState.1.val + (l z).count.val + 1 := by
    rw [Targets,Fintype.card_sum,Fintype.card_unit,size,add_comm]
  rw [Meeting.share,card,size]
  simp only [plan,Histories.block,_root_.Uniform2752.Heavy.Middle.Contact.Block.volume,
    _root_.Uniform2752.Heavy.Middle.Contact.Block.extra,
    _root_.Uniform2752.Heavy.Middle.Contact.Block.runs,cf]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem volume (h : ∀ z, compulsory (f z) ≤ (l z).count.val) (x : History l f) :
    share l f b x / rankSize l f / Fintype.card (Orders l f) =
      charge (plan v k l f) (lengthRead l f b x) := by
  rw [share,rankSize,order_size,← prod_div_distrib,← prod_div_distrib,
    charge,lengthRead,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact prod_congr rfl fun z _ => local_volume l f b v k z (h z) x

end MarkerTerms

#print axioms MarkerTerms.local_volume
#print axioms MarkerTerms.volume
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
