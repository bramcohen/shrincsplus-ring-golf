import Uniform2754IncompleteD1SeedShift

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (thinHorner thinHornerRead)
open _root_.Uniform2754.SideEval.Wide (digit Below)
set_option Elab.async false

def seedLive (r : Row) (w k : ℕ) := if k = 0 then 0 else seedShift r w k

def seedThin (r : Row) (w : ℕ) :=
  thinHorner w (r.lanes+1) (r.lanes+1) (seedLive r w)

theorem seedThinRead {r : Row} {b w : ℕ} (ok : seedFits r b = true)
    (hq : r.lanes ≤ 28) (pad : b+58 ≤ w) :
    Below w (2^(r.lanes+1+(b+28)+1)) (seedThin r w) ∧
    ∀ j c : ℕ, c ≤ r.lanes → digit w (j*(r.lanes+1)+c) (seedThin r w) =
      ∑ k ∈ range (r.lanes+1), k.choose j * digit w c (seedLive r w k) := by
  have src (k : ℕ) (hk : k < r.lanes+1) : Below w (2^(b+28)) (seedLive r w k) := by
    unfold seedLive
    split
    · intro i
      rw [Uniform2754.SideEval.Wide.digitZero]
      positivity
    exact (seedShiftRead ok (by omega) k (by omega)).1
  have eq := thinHornerRead (n:=r.lanes+1) (by omega) src
  exact ⟨eq.1,fun j c hc => eq.2 j c (Nat.lt_succ_of_le hc)⟩

#print axioms seedThinRead
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
