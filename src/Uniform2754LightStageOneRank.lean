import Uniform2754LightStageOneSkip
import Uniform2754LightRootClip

/-! UNTESTED. Rank one of the first successor occupancy from the closed sample. `s.rank 1 (s.state 1)` is `Flow.price` of
`Flow.sample (s.state 1)`; with `Sparse.sample_eq` and `sparse_sample_state_one` that sample is `fastSample`, and with
`Sparse.dot_eq` and `skipDot_fast` the dot is `skipDot`, so `rank1_fast : s.rank 1 (s.state 1) l i g F G` is the fee of the
skipped dot over `fastSample`, for every row. `rank1Fast` is that bank, and `clip` reads only rows `k+i <= 9`, so
`state_two_fast : s.state 2 = clip s.late (rank1Fast s)`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem rank1_fast (s : Setup) (l i g F G : Nat) :
    s.rank 1 (s.state 1) l i g F G =
      Packet.fee l (skipDot (fastSample s (Setup.age s.u 1).1 (Setup.age s.u 1).2) l i g F G
        (pairs (s.stage 1) l)) := by
  show Flow.price (Flow.sample (s.state 1) s.q (Setup.age s.u 1).1 (Setup.age s.u 1).2) (pairs (s.stage 1)) l i g F G = _
  simp only [Flow.price, Flow.memo_eq]
  rw [← Sparse.sample_eq, sparse_sample_state_one, ← Sparse.dot_eq,
    ← skipDot_fast s (Setup.age s.u 1).1 (Setup.age s.u 1).2 l i g F G (pairs (s.stage 1) l)]

def rank1Fast (s : Setup) : Bank := fun l i g F G =>
  Packet.fee l (skipDot (fastSample s (Setup.age s.u 1).1 (Setup.age s.u 1).2) l i g F G (pairs (s.stage 1) l))

theorem state_two_fast (s : Setup) : s.state 2 = clip s.late (rank1Fast s) :=
  (clip_congr s.late (rank1Fast s) (s.rank 1 (s.state 1))
    (fun l i g F G _ => (rank1_fast s l i g F G).symm)).symm

#print axioms rank1_fast
#print axioms state_two_fast
end WarmCore.Intake.Light.Stream
