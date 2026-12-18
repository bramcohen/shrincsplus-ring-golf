import Uniform2754ChainRepairCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paired
variable {I : Type} [Fintype I] [DecidableEq I]
theorem partitionPrice (g : I → Status) (W : I → Bool → ℚ) :
    ((∏ j∈Flex.centers g,W j false) * (∏ j∈Flex.others g,W j true)) =
    ∏ j,W j (!(g j).live) := by
  unfold Flex.centers Flex.others
  rw [←prod_filter_mul_prod_filter_not (s:=univ) (p:=fun j => (g j).live=true)
    (f:=fun j => W j (!(g j).live))]
  congr 1
  · exact prod_congr rfl fun j a => by rw [(mem_filter.mp a).2];rfl
  exact prod_congr rfl fun j a => by rw [Bool.eq_false_iff.mpr (mem_filter.mp a).2];rfl

theorem outsideFactor (T : Finset I) (f : I → ℚ) :
    (∏ j : ↥(Tᶜ),f j.val) * (∏ j : ↥T,f j.val) = ∏ j,f j := by
  change (∏ j∈(Tᶜ).attach,f j.val) * (∏ j∈T.attach,f j.val) = _
  rw [prod_attach (Tᶜ) f,prod_attach T f]
  exact prod_compl_mul_prod _ _

theorem supportSize {T K : Finset (Fin n)} (k : K⊆T) :
    (Flex.centers (orient T K)).card=K.card ∧
    (Flex.others (orient T K)).card=T.card-K.card := by
  have eq : (Flex.centers (orient T K)).card=K.card := by
    refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro i h
      by_contra missing
      have a := (mem_filter.mp h).2
      simp [orient,missing,Status.live] at a
    intro i h
    exact ⟨⟨i,k h⟩,mem_filter.mpr ⟨mem_univ _,by simp [orient,h,Status.live]⟩,rfl⟩
  have total : (Flex.centers (orient T K)).card+(Flex.others (orient T K)).card=T.card := by
    rw [Flex.centers,Flex.others,card_filter_add_card_filter_not,card_univ,Fintype.card_coe]
  exact ⟨eq,by omega⟩
#print axioms outsideFactor
#print axioms supportSize
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

