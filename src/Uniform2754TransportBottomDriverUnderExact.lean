import Uniform2754TransportBottomDriverUnderCap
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

theorem under_exact (Q : ℕ) (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (floor : 3 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m)))
    (win : let r := execute h tp (count (after pg sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q) :
    execute h tp (count (after pg sk (underCap adv (Q-2))) 0) 0 =
      execute h tp (count (after pg sk adv) 0) 0 := by
  let u := calls h (pg .keygen sk)
  have eq (a : Adversary sz) :
      meter h tp (_root_.Alias29.Contest.interact pg sk a pk) u 0 = replay pg h tp sk (a pk) u 0 :=
    replay_eq pg h tp sk (a pk) u 0
  simp only [metered,after,meter_bind,meter_hash,kg,Nat.zero_add] at win ⊢
  rw [eq adv] at win
  rw [eq (underCap adv (Q-2)),eq adv]
  let z := replay pg h tp sk (adv pk) u 0
  have ok := within pg h tp pk z.1 z.2.1 z.2.2 win.1
  have hh : (meter h tp (resolve pg pk z.1) z.2.1 z.2.2).2.1 ≤ Q := win.2
  rw [finish_eq pg h tp sk pk] at hh
  have length : u + z.1.2.length ≤ z.2.1 := replay_length pg h tp sk low (adv pk) u 0
  have hu : 3 ≤ u := floor
  have hq : z.1.2.length ≤ Q-2 := by dsimp only at hh; omega
  have e := restrict_eval pg h tp sk (adv pk) u 0 _ (le_min hq ok)
  unfold underCap
  rw [e]
#print axioms under_exact
end
end Uniform2754.Compiler
