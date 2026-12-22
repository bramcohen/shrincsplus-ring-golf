import Uniform2754WarmReplayWord
import Uniform2754WarmReplayMidpoint
import Uniform2754WarmReplayMessage

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
open Pool
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 3000000

/-- The guard counts saturate at two, and swapped cuts agree. -/
def cache00 : ℤ := replayWord% (fastInput (2^1280) baseGuard (0,0))
def cache01 : ℤ := replayWord% (fastInput (2^1280) baseGuard (0,1))
def cache11 : ℤ := replayWord% (fastInput (2^1280) baseGuard (1,1))
def cache02 : ℤ := replayWord% (fastInput (2^1280) baseGuard (0,2))
def cache12 : ℤ := replayWord% (fastInput (2^1280) baseGuard (1,2))
def cache22 : ℤ := replayWord% (fastInput (2^1280) baseGuard (2,2))

def inputWord (v : Cut) : ℤ :=
  match min v.1 2, min v.2 2 with
  | 0, 0 => cache00
  | 0, 1 => cache01
  | 0, 2 => cache02
  | 1, 0 => cache01
  | 1, 1 => cache11
  | 1, 2 => cache12
  | 2, 0 => cache02
  | 2, 1 => cache12
  | 2, 2 => cache22
  | _, _ => 0

def shiftWords : List ℤ := [
  replayWord% (fastShift (2^1280) 56 0),
  replayWord% (fastShift (2^1280) 56 1),
  replayWord% (fastShift (2^1280) 56 2),
  replayWord% (fastShift (2^1280) 56 3),
  replayWord% (fastShift (2^1280) 56 4),
  replayWord% (fastShift (2^1280) 56 5),
  replayWord% (fastShift (2^1280) 56 6),
  replayWord% (fastShift (2^1280) 56 7),
  replayWord% (fastShift (2^1280) 56 8),
  replayWord% (fastShift (2^1280) 56 9),
  replayWord% (fastShift (2^1280) 56 10),
  replayWord% (fastShift (2^1280) 56 11),
  replayWord% (fastShift (2^1280) 56 12),
  replayWord% (fastShift (2^1280) 56 13),
  replayWord% (fastShift (2^1280) 56 14),
  replayWord% (fastShift (2^1280) 56 15),
  replayWord% (fastShift (2^1280) 56 16),
  replayWord% (fastShift (2^1280) 56 17),
  replayWord% (fastShift (2^1280) 56 18),
  replayWord% (fastShift (2^1280) 56 19),
  replayWord% (fastShift (2^1280) 56 20),
  replayWord% (fastShift (2^1280) 56 21),
  replayWord% (fastShift (2^1280) 56 22),
  replayWord% (fastShift (2^1280) 56 23),
  replayWord% (fastShift (2^1280) 56 24),
  replayWord% (fastShift (2^1280) 56 25),
  replayWord% (fastShift (2^1280) 56 26),
  replayWord% (fastShift (2^1280) 56 27),
  replayWord% (fastShift (2^1280) 56 28),
  replayWord% (fastShift (2^1280) 56 29),
  replayWord% (fastShift (2^1280) 56 30),
  replayWord% (fastShift (2^1280) 56 31),
  replayWord% (fastShift (2^1280) 56 32),
  replayWord% (fastShift (2^1280) 56 33)]

def shiftWord (d : ℕ) := shiftWords[d]?.getD (fastShift (2^1280) 56 d)

theorem inputWord_ok : (List.range 4).all (fun a => (List.range 4).all fun b =>
    decide (inputWord (a,b) = fastInput (2^1280) baseGuard (a,b))) = true := by decide +kernel

theorem shiftWord_ok : (List.range 34).all (fun d =>
    decide (shiftWord d = fastShift (2^1280) 56 d)) = true := by decide +kernel

def safeInput (v : Cut) := if v.1 < 4 ∧ v.2 < 4 then inputWord v else fastInput (2^1280) baseGuard v

theorem safeInput_eq : safeInput = fastInput (2^1280) baseGuard := by
  funext ⟨a,b⟩
  have h := inputWord_ok
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  unfold safeInput
  split
  next e => exact h _ e.1 _ e.2
  rfl

theorem shiftWord_eq : shiftWord = fastShift (2^1280) 56 := by
  funext d
  by_cases hd : d < 34
  · have h := shiftWord_ok
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
    exact h d hd
  have hl : shiftWords.length = 34 := by rfl
  have hn : shiftWords.length ≤ d := by omega
  simp [shiftWord,List.getElem?_eq_none hn]

def cachedMessage (L : Group) :=
  ((Pool.grouped L).map fun z => safeInput z.1 * eval z.2 shiftWord).sum

theorem cachedMessage_eq (L : Group) :
    cachedMessage L = fastMessage (2^1280) 56 baseGuard L := by
  rw [cachedMessage,safeInput_eq,shiftWord_eq,fastMessage]

#print axioms cachedMessage_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
