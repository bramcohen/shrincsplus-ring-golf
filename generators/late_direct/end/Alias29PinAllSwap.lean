import Alias29PinAllMemo
namespace Alias29.FastEnd
theorem backSwap (A B : Book) (ha : A.valid) (hb : B.valid) (T : Function3) :
    stageB A T = stageB B T := by
  have h : take A=take B := by
    funext k j d i
    simp only [take,Book.readEq _ _ _ A ha,Book.readEq _ _ _ B hb]
  funext z i l
  simp only [stageB,h]
theorem mergeMemo (a b : Memo) (p : Nat) {F : Function3} (ha : a.test F=true)
    (hb : b.test F=true) : (Memo.fork p a b).test F=true := by
  rw [Memo.test,ha,hb];rfl
end Alias29.FastEnd
