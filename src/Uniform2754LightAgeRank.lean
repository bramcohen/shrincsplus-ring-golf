import Uniform2754LightColumnCut
import Uniform2754LightRankSkip
import Uniform2754LightTenAge
import Uniform2754LightTailRank

namespace WarmCore.Intake.Light.Stream
open Token

def tenSample (W : Occupancy) (q a b : Nat) : Samples := fun k i g F G m =>
  let d := a^(q-(k+i+g))
  let ac := Flow.memo (tenAge W q a b large) k i g F G
  (Bits.part 1024 ac m + (d-1))/d

theorem tenSample_eq (s : Setup) (n : Nat) (hn : 1 < n) (q a b : Nat) :
    tenSample (s.state (n+1)) q a b = Sparse.sample (s.state (n+1)) q a b := by
  funext k i g F G m
  simp only [tenSample, Sparse.sample, tenAge_eq s n hn]

def tenRank (s : Setup) (j : Nat) (W : Occupancy) : Bank :=
  let ab := Setup.age s.u j
  Flow.memo fun l i g F G =>
    if gone j i g then 0 else Packet.fee l
      (narrowDot (tenSample W s.q ab.1 ab.2) l i g F G (pairs (s.stage j) l))

theorem tenRank_eq (s : Setup) (n : Nat) (hn : 1 < n) :
    tenRank s (n+1) (s.state (n+1)) = tailPrice s (n+1) (s.state (n+1)) := by
  funext l i g F G
  simp only [tenRank, tailPrice, Flow.memo_eq, tenSample_eq s n hn, narrowDot_eq s (n+1) (by omega),
    skipDot_of _ (bigZero_sample _ (fun k i g c F G C hk => state_succ_big s n k i g c F G C hk)
      s.q (Setup.age s.u (n+1)).1 (Setup.age s.u (n+1)).2)]

#print axioms tenRank_eq
end WarmCore.Intake.Light.Stream
