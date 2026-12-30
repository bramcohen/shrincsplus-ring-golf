import HeavyMarkerRank2752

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

def rankSize := ∏ z : Fin 11, (radix z.val : ℚ)^Fintype.card (Targets l f z)

theorem residual_le (k : Fin 3) (o : Labels l f q) (P : History l f → Prop)
    (Q : Rest k q → Prop)
    (h : ∀ p, Q p → ∃ a : History l f, ranks l f a = selectRanks (namesAt l f o) p.1 ∧
      ∀ x, tracks l f b a x → P x) :
    (avg fun p => if Q p then (1:ℚ) else 0) ≤
      (∑ x, if P x then share l f b x else 0) / rankSize l f := by
  let G := fun p : Rest k q => weighted l f b P (selectRanks (namesAt l f o) p.1)
  have go (p : Rest k q) : (if Q p then (1:ℚ) else 0) ≤ G p := by
    split
    · rename_i ok
      obtain ⟨a,eq,all⟩ := h p ok
      unfold G
      rw [← eq]
      exact weighted_one l f b P a all
    exact weighted_nn ..
  letI : Nonempty (Event.Other k) := ⟨⟨0,by positivity⟩⟩
  refine (avgMono go).trans_eq ?_
  rw [avgProd]
  simp only [G,avgConst]
  rw [project_mean (namesAt l f o) (weighted l f b P),avg,weighted_sum,slice_card,Nat.cast_prod]
  simp only [Nat.cast_pow,rankSize]

abbrev Orders := ∀ z, Equiv.Perm (Fin ((l z).count.val - compulsory (f z)))

theorem order_size :
    (Fintype.card (Orders l f) : ℚ) =
      ∏ z, (((l z).count.val - compulsory (f z)).factorial : ℚ) := by
  simp only [Orders,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin,Nat.cast_prod]

end MarkerTerms

#print axioms MarkerTerms.residual_le
#print axioms MarkerTerms.order_size
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
