import Uniform2754WarmReplayMass
import Uniform2754RimArithmeticGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
open _root_.Uniform2754.WarmReplayDigit Pool
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def fastInput (B : ℤ) (T : Moments) (v : Cut) :=
  ((List.range 29).map fun i => ((List.range (29-i)).map fun j =>
    inputs T v i j * B^(28-i+29*j)).sum).sum

def fastShift (B : ℤ) (A d : ℕ) :=
  ((List.range 29).map fun g => shifts A d g * B^(29*g)).sum

def fastMessage (B : ℤ) (A : ℕ) (T : Moments) (L : Group) :=
  ((Pool.grouped L).map fun z => fastInput B T z.1 * eval z.2 (fastShift B A)).sum

theorem fastMessage_eq (B : ℤ) (A : ℕ) (T : Moments) (L : Group) :
    fastMessage B A T L = message B A T L := by
  unfold message
  rw [←grouped_sum L (fun v d => inputPack B (inputs T v) * shiftPack B (shifts A d))]
  simp only [fastMessage,eval_left,fastInput,inputPack,shiftPack,listSum]
  rfl

def term (w A : ℕ) (T : Moments) (p : Pattern) (L : Group) (c : ℕ) :=
  (series w c (fastRanks p) (29-c) : ℤ) * fastMessage (2^w) A T L

theorem term_eq (w A : ℕ) (T : Moments) (p : Pattern) (L : Group) (c : ℕ) :
    term w A T p L c =
      rankPack (2^w) c (ranks p c) * message (2^w) A T L := by
  rw [term,fastMessage_eq,rankPack_eq w c p _ (readRanks_eq p c)]

#print axioms term_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
