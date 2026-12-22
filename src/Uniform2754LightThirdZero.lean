import Uniform2754LightSecondFoldZero
import Uniform2754LightThirdSlots

namespace WarmCore.Intake.Light.Stream
open Token

def secondSample (s : Setup) (q a b : Nat) : Samples := fun k i g F G m =>
  let d := a^(q-(k+i+g))
  let ac := Flow.memo (secondAge s q a b large) k i g F G
  (Bits.part 1024 ac m + (d-1))/d

theorem secondSample_eq (s : Setup) (q a b : Nat) :
    secondSample s q a b = Sparse.sample (s.state 2) q a b := by
  funext k i g F G m
  simp only [secondSample, Sparse.sample, secondAge_eq]

def thirdZero (s : Setup) : Occupancy :=
  let ab := Setup.age s.u 2
  let V := secondSample s s.q ab.1 ab.2
  clip s.late (Flow.memo fun l i g F G =>
    if gone 2 i g then 0 else
      Packet.fee l (narrowDot V l i g F G (pairs (s.stage 2) l)))

theorem thirdZero_eq (s : Setup) : thirdZero s = thirdSlots s := by
  simp only [thirdZero, thirdSlots, secondSample_eq, shortSecond_eq]

#print axioms thirdZero_eq
end WarmCore.Intake.Light.Stream
