import Uniform2754TransportBottomDriverLifetime
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins meter meter_bind meter_hash metered execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
    (adv : Adversary sz) (pk : PublicKey)

theorem within (z : Option (Forgery sz) × SigningLog sz) (u i : ℕ)
    (ok : (meter h tp (resolve pg pk z) u i).1 = true) : z.2.WithinLifetime := by
  rcases z with ⟨_|v,log⟩
  · change false = true at ok
    contradiction
  simp only [resolve,meter_bind,meter_hash] at ok
  have he : (decide log.WithinLifetime && evalWithAnswerFn h (checkForgery pg pk log v)) = true := ok
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp he).1

theorem limited_exact (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (win : (execute h tp (count (after pg sk adv) 0) 0).1 = true) :
    execute h tp (count (after pg sk (limited adv)) 0) 0 =
      execute h tp (count (after pg sk adv) 0) 0 := by
  let u := calls h (pg .keygen sk)
  have eq (a : Adversary sz) :
      meter h tp (_root_.Alias29.Contest.interact pg sk a pk) u 0 = replay pg h tp sk (a pk) u 0 :=
    replay_eq pg h tp sk (a pk) u 0
  simp only [metered,after,meter_bind,meter_hash,kg,Nat.zero_add] at win ⊢
  rw [eq adv] at win
  rw [eq (limited adv),eq adv]
  let z := replay pg h tp sk (adv pk) u 0
  have ok := within pg h tp pk z.1 z.2.1 z.2.2 win
  have e := restrict_eval pg h tp sk (adv pk) u 0 LIFETIME ok
  unfold limited
  rw [e]

#print axioms limited_exact
end
end Uniform2754.Compiler
