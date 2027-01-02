import Alias29EndFull

/-! Cut 2 replacement for NativeExtraHub: reuses the a+r ≤ 29 List DP from Alias29EndFull,
eliminating the 10 private NativeExtraBack0..27 files.
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd.Extra

def readB : Function3 := previous

theorem beq : readB = previous := rfl

theorem swapOut (A B : Book) (ha : A.valid) (hb : B.valid) (T : Function3) :
    stageF A T = stageF B T := by
  have h : take A = take B := by
    funext k j d i
    simp only [take, Book.readEq _ _ _ A ha, Book.readEq _ _ _ B hb]
  funext z i l
  simp only [stageF, h]

#print axioms beq
#print axioms swapOut
end Alias29.FastEnd.Extra
