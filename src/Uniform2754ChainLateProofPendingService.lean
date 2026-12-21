import Uniform2754ChainLateProofRestartSite

/-! A direction change prevents both lanes of the pending pair from
providing a direct observation at their processing date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

theorem pendingAway (z : Site) (a b : Bool) :
    alternate (Alias29.step z (!a)) b ≠ Alias29.step z a := by
  intro eq
  have e := congrArg Fin.val eq
  simp only [alternate,ringSite,Alias29.step,Nat.add_assoc,Nat.mod_add_mod] at e
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  cases a <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true]
    at e <;> omega

theorem pendingOther (z : Site) (a b : Bool) :
    alternate (Alias29.step z (!a)) b ≠ alternate (Alias29.step z a) a := by
  intro eq
  have e := congrArg Fin.val eq
  simp only [alternate,ringSite,Alias29.step,Nat.add_assoc,Nat.mod_add_mod] at e
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  cases a <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true]
    at e <;> omega

theorem pendingNoDirect {w y : Path} {t : ℕ} {b : Bool}
    (ne : y.site (t+1) ≠ Sibling w t)
    (pair : Pair (y.site (t+1)) (Alias29.step (Sibling w t) b))
    (turn : w.dir (t+1) ≠ w.dir t) (u : Bool) :
    ¬directObservation w y (t+1) u := by
  intro h
  have e : (!(w.dir (t+1))) = w.dir t := by
    cases h₀ : w.dir t <;> cases h₁ : w.dir (t+1) <;> simp_all
  have loc := directFixed h
  rw [pairFixed ne pair,Path.follows,e,Sibling] at loc
  exact loc.elim (pendingAway _ _ _) (pendingOther _ _ _)

#print axioms pendingNoDirect
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
