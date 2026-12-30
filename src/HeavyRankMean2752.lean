import HeavyRankExchange2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

namespace Projection
open Paths Reentry GuardPower.Exchange
attribute [local irreducible] Finset.univ
variable {I : Type} {J : Fin 11 → Type} (e : ∀ z, J z ↪ I)
variable [Fintype I] [DecidableEq I] [∀ z, Fintype (J z)] [∀ z, DecidableEq (J z)]

theorem project_mean (P : Slice J → ℚ) :
    avg (fun y => P (selectRanks e y)) = avg P := by
  letI : Nonempty (Slice J) := ⟨fun z _ => ⟨0,(Paths.limits z.val).1⟩⟩
  letI : Nonempty (Strip I) := ⟨fun z _ => ⟨0,(Paths.limits z.val).1⟩⟩
  have t := avgCongr (changeRanks e) (fun v => P (selectRanks e v.1))
  simp only [select_swap] at t
  rw [avgProd,avgProd (fun v : Strip I × Slice J => P v.2)] at t
  simpa only [avgConst] using t

theorem slice_card :
    Fintype.card (Slice J) = ∏ z : Fin 11, radix z.val ^ Fintype.card (J z) := by
  simp only [Slice,Ranked,Fintype.card_pi,Fintype.card_fun,Fintype.card_fin,prod_const,card_univ]

theorem project_le (G : Strip I → ℚ) (P : Slice J → ℚ)
    (h : ∀ y, G y ≤ P (selectRanks e y)) :
    avg G ≤ (∑ x, P x) / ∏ z : Fin 11, (radix z.val : ℚ) ^ Fintype.card (J z) := by
  refine (avgMono h).trans_eq ((project_mean e P).trans ?_)
  rw [avg,slice_card,Nat.cast_prod]
  simp only [Nat.cast_pow]

end Projection

#print axioms Projection.project_mean
#print axioms Projection.slice_card
#print axioms Projection.project_le
end Meeting
end
end Uniform2752.Heavy.Middle
