import Uniform2754WarmReplayWord
import Uniform2754WarmReplayMessage

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract.Top
open Pool
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 3000000

/-- Inputs used by the four early slots. Other cuts use the original formula. -/
def inputWord (v : Cut) : ℤ :=
  match v with
  | (0,0) => replayWord% (fastInput (2^2048) WarmGrid.midpoint (0,0))
  | (0,1) => replayWord% (fastInput (2^2048) WarmGrid.midpoint (0,1))
  | (0,2) => replayWord% (fastInput (2^2048) WarmGrid.midpoint (0,2))
  | (0,3) => replayWord% (fastInput (2^2048) WarmGrid.midpoint (0,3))
  | (1,1) => replayWord% (fastInput (2^2048) WarmGrid.midpoint (1,1))
  | (1,2) => replayWord% (fastInput (2^2048) WarmGrid.midpoint (1,2))
  | (1,3) => replayWord% (fastInput (2^2048) WarmGrid.midpoint (1,3))
  | (2,3) => replayWord% (fastInput (2^2048) WarmGrid.midpoint (2,3))
  | _ => fastInput (2^2048) WarmGrid.midpoint v

def shiftWords : List ℤ := [
  replayWord% (fastShift (2^2048) 179 0),
  replayWord% (fastShift (2^2048) 179 1),
  replayWord% (fastShift (2^2048) 179 2),
  replayWord% (fastShift (2^2048) 179 3),
  replayWord% (fastShift (2^2048) 179 4),
  replayWord% (fastShift (2^2048) 179 5),
  replayWord% (fastShift (2^2048) 179 6),
  replayWord% (fastShift (2^2048) 179 7),
  replayWord% (fastShift (2^2048) 179 8),
  replayWord% (fastShift (2^2048) 179 9),
  replayWord% (fastShift (2^2048) 179 10),
  replayWord% (fastShift (2^2048) 179 11),
  replayWord% (fastShift (2^2048) 179 12),
  replayWord% (fastShift (2^2048) 179 13),
  replayWord% (fastShift (2^2048) 179 14),
  replayWord% (fastShift (2^2048) 179 15),
  replayWord% (fastShift (2^2048) 179 16),
  replayWord% (fastShift (2^2048) 179 17),
  replayWord% (fastShift (2^2048) 179 18),
  replayWord% (fastShift (2^2048) 179 19),
  replayWord% (fastShift (2^2048) 179 20),
  replayWord% (fastShift (2^2048) 179 21),
  replayWord% (fastShift (2^2048) 179 22),
  replayWord% (fastShift (2^2048) 179 23),
  replayWord% (fastShift (2^2048) 179 24),
  replayWord% (fastShift (2^2048) 179 25),
  replayWord% (fastShift (2^2048) 179 26),
  replayWord% (fastShift (2^2048) 179 27),
  replayWord% (fastShift (2^2048) 179 28),
  replayWord% (fastShift (2^2048) 179 29),
  replayWord% (fastShift (2^2048) 179 30),
  replayWord% (fastShift (2^2048) 179 31),
  replayWord% (fastShift (2^2048) 179 32),
  replayWord% (fastShift (2^2048) 179 33),
  replayWord% (fastShift (2^2048) 179 34),
  replayWord% (fastShift (2^2048) 179 35),
  replayWord% (fastShift (2^2048) 179 36),
  replayWord% (fastShift (2^2048) 179 37),
  replayWord% (fastShift (2^2048) 179 38),
  replayWord% (fastShift (2^2048) 179 39),
  replayWord% (fastShift (2^2048) 179 40),
  replayWord% (fastShift (2^2048) 179 41),
  replayWord% (fastShift (2^2048) 179 42),
  replayWord% (fastShift (2^2048) 179 43),
  replayWord% (fastShift (2^2048) 179 44),
  replayWord% (fastShift (2^2048) 179 45),
  replayWord% (fastShift (2^2048) 179 46),
  replayWord% (fastShift (2^2048) 179 47),
  replayWord% (fastShift (2^2048) 179 48),
  replayWord% (fastShift (2^2048) 179 49),
  replayWord% (fastShift (2^2048) 179 50),
  replayWord% (fastShift (2^2048) 179 51),
  replayWord% (fastShift (2^2048) 179 52),
  replayWord% (fastShift (2^2048) 179 53),
  replayWord% (fastShift (2^2048) 179 54),
  replayWord% (fastShift (2^2048) 179 55),
  replayWord% (fastShift (2^2048) 179 56),
  replayWord% (fastShift (2^2048) 179 57),
  replayWord% (fastShift (2^2048) 179 58),
  replayWord% (fastShift (2^2048) 179 59),
  replayWord% (fastShift (2^2048) 179 60),
  replayWord% (fastShift (2^2048) 179 61),
  replayWord% (fastShift (2^2048) 179 62),
  replayWord% (fastShift (2^2048) 179 63),
  replayWord% (fastShift (2^2048) 179 64),
  replayWord% (fastShift (2^2048) 179 65),
  replayWord% (fastShift (2^2048) 179 66),
  replayWord% (fastShift (2^2048) 179 67),
  replayWord% (fastShift (2^2048) 179 68),
  replayWord% (fastShift (2^2048) 179 69),
  replayWord% (fastShift (2^2048) 179 70),
  replayWord% (fastShift (2^2048) 179 71),
  replayWord% (fastShift (2^2048) 179 72),
  replayWord% (fastShift (2^2048) 179 73),
  replayWord% (fastShift (2^2048) 179 74),
  replayWord% (fastShift (2^2048) 179 75),
  replayWord% (fastShift (2^2048) 179 76),
  replayWord% (fastShift (2^2048) 179 77),
  replayWord% (fastShift (2^2048) 179 78),
  replayWord% (fastShift (2^2048) 179 79),
  replayWord% (fastShift (2^2048) 179 80),
  replayWord% (fastShift (2^2048) 179 81),
  replayWord% (fastShift (2^2048) 179 82),
  replayWord% (fastShift (2^2048) 179 83),
  replayWord% (fastShift (2^2048) 179 84),
  replayWord% (fastShift (2^2048) 179 85),
  replayWord% (fastShift (2^2048) 179 86),
  replayWord% (fastShift (2^2048) 179 87),
  replayWord% (fastShift (2^2048) 179 88),
  replayWord% (fastShift (2^2048) 179 89),
  replayWord% (fastShift (2^2048) 179 90),
  replayWord% (fastShift (2^2048) 179 91),
  replayWord% (fastShift (2^2048) 179 92),
  replayWord% (fastShift (2^2048) 179 93),
  replayWord% (fastShift (2^2048) 179 94),
  replayWord% (fastShift (2^2048) 179 95),
  replayWord% (fastShift (2^2048) 179 96)]

def shiftWord (d : ℕ) := shiftWords[d]?.getD (fastShift (2^2048) 179 d)

theorem inputWord_ok : (List.range 4).all (fun a => (List.range 4).all fun b =>
    decide (inputWord (a,b) = fastInput (2^2048) WarmGrid.midpoint (a,b))) = true := by decide +kernel

theorem shiftWord_ok : (List.range 97).all (fun d =>
    decide (shiftWord d = fastShift (2^2048) 179 d)) = true := by decide +kernel

def safeInput (v : Cut) := if v.1 < 4 ∧ v.2 < 4 then inputWord v else fastInput (2^2048) WarmGrid.midpoint v

theorem safeInput_eq : safeInput = fastInput (2^2048) WarmGrid.midpoint := by
  funext ⟨a,b⟩
  have h := inputWord_ok
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  unfold safeInput
  split
  next e => exact h _ e.1 _ e.2
  rfl

theorem shiftWord_eq : shiftWord = fastShift (2^2048) 179 := by
  funext d
  by_cases hd : d < 97
  · have h := shiftWord_ok
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
    exact h d hd
  have hl : shiftWords.length = 97 := by rfl
  have hn : shiftWords.length ≤ d := by omega
  simp [shiftWord,List.getElem?_eq_none hn]

def cachedMessage (L : Group) :=
  ((Pool.grouped L).map fun z => safeInput z.1 * eval z.2 shiftWord).sum

theorem cachedMessage_eq (L : Group) :
    cachedMessage L = fastMessage (2^2048) 179 WarmGrid.midpoint L := by
  rw [cachedMessage,safeInput_eq,shiftWord_eq,fastMessage]

#print axioms cachedMessage_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract.Top
