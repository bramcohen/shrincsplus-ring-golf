import Alias29PinWeight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumTo f n + f n
theorem sumList (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ((List.range n).map f).sum := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp [sumTo,List.range_succ,ih]
def counts (h : ℕ) : ℕ → ℤ → ℤ → ℕ
  | 0,_,r => if r=size h then 1 else 0
  | m+1,l,r => if r=size h then 0 else
    sumTo (fun i => if legal h l r i then counts h m r (endpoint h r i) else 0) h
theorem sameCounts (h m : ℕ) (l r : ℤ) :
    (routes h h m l r).length = counts h m l r := by
  induction m generalizing l r with
  | zero => simp [routes,counts];split <;> rfl
  | succ m ih =>
    rw [levelLen,counts]
    split
    · rename_i e
      have n (i : ℕ) : ¬legal h l r i := fun g => (not_lt.mpr
        ((show R h i (tile h r i).2 ≤ size h from min_le_left _ _).trans e.ge)) g.2.2
      simp [n]
    simp only [sumList,ih]
theorem sameLast (h m : ℕ) (ne : m ≠ 1) :
    (lastRoutes h m).length = counts h m (-1) 0 := by
  simp [lastRoutes,ne,sameCounts]
#print axioms sameLast
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
