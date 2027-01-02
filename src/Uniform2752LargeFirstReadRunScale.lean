import Uniform2752LargeFirstReadSinkRate
import Uniform2752LargeFirstReadTimes

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

variable {t : Timeline} {c : Change} {p : Tariff} {k : Fin 3}
    (r : Ticket) (x : p.History k t c) (law : Fin 11 → Law)
local notation "pt" => p.runPoint k t r c x

theorem extra_power (a : Runs t c) (kind : Sum.isLeft a = false) :
    2^((pt a).finish - (pt a).start) = 2 * (p.volume k t r c x a : ℚ) := by
  have lt := (p.run_times k t r c x a).2.1
  unfold volume
  dsimp only
  rcases a with u|u
  · contradiction
  rw [Sum.elim_inr,Nat.cast_pow,Nat.cast_ofNat,← pow_succ']
  congr 1
  omega

theorem extra_scale (a : Extras t c) :
    runRate r x law (.inr (.inl a)) =
      (((law a.1).price (t.state a.1.castSucc).2 -
        Reads.runRank t c pt a : ℕ) : ℚ) / Retained.Prefix.scale (pt (.inr (.inl a))) := by
  rw [Retained.Prefix.scale,extra_power r x _ rfl]
  simp only [runRate,Sum.elim_inr,Sum.elim_inl,extraRate,one_div,div_eq_mul_inv,
    mul_inv_rev]
  ring

theorem continued_rate (a : Runs t c) (cont : (pt a).continued = true) :
    runRate r x law a = 1 / 2^((pt a).finish - (pt a).start) := by
  rcases a with a|a|a
  · simp [runRate,volume]
  · contradiction
  rw [extra_power r x _ rfl]
  simp only [runRate,Sum.elim_inr,one_div,mul_inv_rev]
  ring

#print axioms extra_scale
#print axioms continued_rate
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
