import Uniform2754LightStageTwoGuard
import Uniform2754LightStageOneRank

/-! UNTESTED. Rank of any clipped state as a skipped fee bank. For a stage state `s.state (n+1)` (vanishing for `k+i > 9`,
`state_succ_big`) the rank `s.rank (n+1)` is `Packet.fee` of `skipDot` over the streamed sample (`rank_skip`), the general
form of `rank1_fast`. `rankSkip s n` is that bank and `state_succ_succ_skip : s.state (n+2) = clip s.late (rankSkip s n)`.
For `n = 0` this is `state_two_fast` without the closed sample. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem rank_skip (s : Setup) (n l i g F G : Nat) :
    s.rank (n+1) (s.state (n+1)) l i g F G =
      Packet.fee l (skipDot (Sparse.sample (s.state (n+1)) s.q (Setup.age s.u (n+1)).1 (Setup.age s.u (n+1)).2)
        l i g F G (pairs (s.stage (n+1)) l)) := by
  show Flow.price (Flow.sample (s.state (n+1)) s.q (Setup.age s.u (n+1)).1 (Setup.age s.u (n+1)).2)
    (pairs (s.stage (n+1))) l i g F G = _
  simp only [Flow.price, Flow.memo_eq]
  rw [← Sparse.sample_eq, ← Sparse.dot_eq,
    skipDot_of _ (bigZero_sample _ (fun k i g c F G C hk => state_succ_big s n k i g c F G C hk) _ _ _)]

def rankSkip (s : Setup) (n : Nat) : Bank := fun l i g F G =>
  Packet.fee l (skipDot (Sparse.sample (s.state (n+1)) s.q (Setup.age s.u (n+1)).1 (Setup.age s.u (n+1)).2)
    l i g F G (pairs (s.stage (n+1)) l))

theorem state_succ_succ_skip (s : Setup) (n : Nat) : s.state (n+2) = clip s.late (rankSkip s n) :=
  (clip_congr s.late (rankSkip s n) (s.rank (n+1) (s.state (n+1)))
    (fun l i g F G _ => (rank_skip s n l i g F G).symm)).symm

theorem squareSkipSucc_test (s : Setup) (n : Nat) (h : squareSkipN s (n+2) (clip s.late (rankSkip s n)) = true) :
    s.test (n+2) = true :=
  squareSkipN_test s (n+1) (by rw [state_succ_succ_skip s n]; exact h)

#print axioms rank_skip
#print axioms state_succ_succ_skip
#print axioms squareSkipSucc_test
end WarmCore.Intake.Light.Stream
