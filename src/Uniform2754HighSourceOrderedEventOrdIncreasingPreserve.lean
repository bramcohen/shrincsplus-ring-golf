import Uniform2754HighSourceOrderedEventOrdIncreasingStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (endPay : Res → Bool → ℚ)

theorem backward_increasing (he : Increasing endPay) (n : ℕ) :
    Increasing (backward k a pat endPay n) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    let F := backward k a pat endPay n
    constructor
    · intro m m' h c
      have hsub : ∀ b c : Bool, F (Function.update m d b) c ≤ F (Function.update m' d b) c :=
        fun b c => ih.mask _ _ (update_sub h d (fun e => e)) c
      cases c
      · exact away_mono k (a+d.val) (hsub false false) (hsub true false) (hsub false true)
      exact div_le_div_of_nonneg_right (add_le_add (hsub true false) (hsub (pat d) true))
        (by norm_num)
    intro m
    exact here_above k (a+d.val) (update_more ih m d true false)
      (ih.companion (Function.update m d false)) (update_more ih m d (pat d) true)

theorem increasing_checks (he : Increasing endPay) : Checks k a pat endPay := by
  intro d m
  have h := backward_increasing k a pat endPay he (4-(d.val+1))
  exact ⟨update_more h m d true false,h.companion _⟩

#print axioms increasing_checks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
