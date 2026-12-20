import Uniform2754HighSourceOrderedEventOrdFrontOrder

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Fin 4) (endPay : Res → Bool → ℚ)

theorem after_front (he : FrontPay p endPay) (n : ℕ) (hn : n+p.val ≤ 3) (m : Res) :
    frontBack k a pat p endPay n m false ≤ frontBack k a pat p endPay n m true := by
  induction n generalizing m with
  | zero => exact he.companion m
  | succ n ih =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    have hd : d ≠ p := by
      intro h
      have e := congrArg Fin.val h
      change 3-n = p.val at e
      omega
    let W := fun b => frontBack k a pat p endPay n (Function.update m d b)
    have hs : ∀ c, W false c ≤ W true c :=
      front_mono k a pat p endPay he n _ _ (better_hit p d m hd)
    have hb : W false true ≤ W (pat d) true := by
      cases pat d
      · exact le_rfl
      exact hs true
    change frontRow p d (dailyRate k (a+d.val)) (W false false) (W true false) (W false true)
      ≤ (W true false + W (pat d) true)/2
    rw [frontRow,if_neg hd]
    exact here_above k (a+d.val) (hs false) (ih (by omega) _) hb

theorem front_checks (he : FrontPay p endPay) :
    FrontRows k a pat p (frontPrices k a pat p endPay) where
  nn i _ := front_nn k a pat p endPay he.nn (4-i)
  hit d m := by
    dsimp only
    split
    next h =>
      subst d
      exact front_mono k a pat p endPay he (4-(p.val+1)) _ _ (better_front p m) false
    next h =>
      exact front_mono k a pat p endPay he (4-(d.val+1)) _ _ (better_hit p d m h) false
  entry d m hd := after_front k a pat p endPay he (4-(d.val+1)) (by omega) _
  away d m := (front_eq k a pat p endPay d m false).symm.le
  here d m := (front_eq k a pat p endPay d m true).symm.le

#print axioms front_checks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
