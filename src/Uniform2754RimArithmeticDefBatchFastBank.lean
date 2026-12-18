import Uniform2754RimArithmeticFusionCompact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
/-- Store only one natural per rank list. The decoded list is always checked against compact. -/
def readAtom (value : ℕ) : RankAtom :=
  (Nat.land value 32767,
   Nat.land (Nat.shiftRight value 15) 32767,
   Nat.land (Nat.shiftRight value 30) 524287,
   Nat.land (Nat.shiftRight value 49) 524287,
   Nat.land (Nat.shiftRight value 68) 4095)
def readBank (n value : ℕ) : List RankAtom :=
  Nat.rec [] (fun i t => readAtom (Nat.shiftRight value (Nat.mul 80 i)) :: t) n
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
