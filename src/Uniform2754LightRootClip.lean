import Uniform2754LightRootRank
import Uniform2754LightRootClosed

/-! UNTESTED. The first successor occupancy from closed root data. `rank0Fast` is rank zero with the root rows `g = G = 0`
given by the closed sample sum (`rootTerm`: `feed_root` and `sample_start_root` applied to `rank_root_row`) and every other
row zero (`rank_root_off`). It agrees with `s.rank 0 (s.state 0)` on every row `l < 10` (`rank0Fast_eq`), and `clip` reads
only rows `k+i <= 9` (`clip_congr`), so `state_one_fast : s.state 1 = clip s.late (rank0Fast s)`. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

def rootTerm (s : Setup) (l i F n : Nat) : Nat :=
  ((Bits.part 1024 (Flow.start digit s.u s.q s.early s.late (l-n) i 0 0 F 0 0 *
      ((Setup.age s.u 0).1 + (Setup.age s.u 0).2*large)^(s.q-((l-n)+i))) n +
    ((Setup.age s.u 0).1^(s.q-((l-n)+i+0)) - 1)) / (Setup.age s.u 0).1^(s.q-((l-n)+i+0))) *
    pairs (s.stage 0) l n 0

def rank0Fast (s : Setup) : Bank := fun l i g F G =>
  if g = 0 ∧ G = 0 then Packet.fee l (accumulate (fun n => rootTerm s l i F n) (l+1)) else 0

theorem rank_root_closed (s : Setup) (l i F : Nat) :
    s.rank 0 (s.state 0) l i 0 F 0 = Packet.fee l (accumulate (fun n => rootTerm s l i F n) (l+1)) := by
  rw [rank_root_row]
  refine congrArg (Packet.fee l) (Flow.accumulate_congr _ _ (l+1) (fun n => ?_))
  rw [WarmCore.Intake.feed_root]
  exact congrArg (fun x => x * pairs (s.stage 0) l n 0)
    (Flow.sample_start_root digit s.u s.q s.early s.late _ _ (l-n) i F n)

theorem rank0Fast_eq (s : Setup) (l i g F G : Nat) (e : l < 10) :
    rank0Fast s l i g F G = s.rank 0 (s.state 0) l i g F G := by
  unfold rank0Fast
  by_cases h : g = 0 ∧ G = 0
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    exact (rank_root_closed s l i F).symm
  · rw [if_neg h, rank_root_off s l i g F G e (by omega)]

theorem clip_congr (late : Nat) (R1 R2 : Bank) (h : ∀ l i g F G, l < 10 → R1 l i g F G = R2 l i g F G) :
    clip late R1 = clip late R2 := by
  funext k i g c F G C
  unfold clip
  by_cases hk : k + i > 9
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk]
    unfold Flow.trim WarmCore.Intake.read
    rw [h (k+i) g c G C (by omega)]

theorem state_one_fast (s : Setup) : s.state 1 = clip s.late (rank0Fast s) :=
  (clip_congr s.late (rank0Fast s) (s.rank 0 (s.state 0))
    (fun l i g F G e => rank0Fast_eq s l i g F G e)).symm

#print axioms rank0Fast_eq
#print axioms state_one_fast
end WarmCore.Intake.Light
