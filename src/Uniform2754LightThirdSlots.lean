import Uniform2754LightColumnCut
import Uniform2754LightSecondClip
import Uniform2754LightTailRank

namespace WarmCore.Intake.Light.Stream
open Token

def thirdSlots (s : Setup) : Occupancy :=
  let ab := Setup.age s.u 2
  let V := Sparse.sample (shortSecond s) s.q ab.1 ab.2
  clip s.late (Flow.memo fun l i g F G =>
    if gone 2 i g then 0 else
      Packet.fee l (narrowDot V l i g F G (pairs (s.stage 2) l)))

theorem thirdSlots_eq (s : Setup) : thirdSlots s = s.state 3 := by
  rw [← clip_tailPrice s 2]
  unfold thirdSlots
  apply clip_congr
  intro l i g F G _
  simp only [shortSecond_eq, narrowDot_eq s 2 (by decide), tailPrice, Flow.memo_eq,
    skipDot_of _ (bigZero_sample _ (fun k i g c F G C hk => state_succ_big s 1 k i g c F G C hk)
      s.q (Setup.age s.u 2).1 (Setup.age s.u 2).2)]

#print axioms thirdSlots_eq
end WarmCore.Intake.Light.Stream
