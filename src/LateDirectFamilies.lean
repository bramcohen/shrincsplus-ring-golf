import Uniform2754LateProductRateBoxEq

namespace Uniform2754.LateProduct.Fast.Box
open Alias29 PairLite
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

/-- Equal starting slots, radix, height and alphabet give identical rates. -/
theorem same_eval {u v b c : ℕ} (start : starts u b = starts v c)
    (size : FastRows.radix b = FastRows.radix c)
    (height : FastRows.cap b = FastRows.cap c)
    (table : FastRows.lookup b = FastRows.lookup c) :
    eval u b = eval v c := by
  have mass : FastEnd.fastMass b = FastEnd.fastMass c := by
    funext x y z w
    simp only [FastEnd.fastMass, FastEnd.projChunk, FastEnd.projectAll, size, height, table]
  have count : FastRows.cnt b = FastRows.cnt c := by
    funext x y z w
    simp only [FastRows.cnt, FastRows.chunk, FastRows.packed, size, table]
  have outer : side b = side c := by
    funext a f
    simp only [side, height]
  have pointEq : point u b = point v c := by
    funext e r i a z w x y
    simp only [point, base, mass, start, offer0, offer1, center, reserve, count, size, height]
  have innerEq : inner u b = inner v c := by
    funext e r i a j z w
    simp only [inner, outer, pointEq]
  have gatherEq : gather u b = gather v c := by
    funext e l r i j f g o
    simp only [gather, start, outer, offer2, offer3, reserve, count, size, height, innerEq] <;> rfl
  funext e l i o a
  simp only [eval, quote, gatherEq]

def family (u b : ℕ) :=
  if b = 0 then eval 16 0 else if b = 1 then eval u 1 else
  if b < 8 then eval 16 2 else eval 16 8

theorem family_eq (u b : ℕ) : family u b = eval u b := by
  by_cases top : b = 0
  · subst b
    change eval 16 0 = eval u 0
    exact same_eval rfl rfl rfl rfl
  by_cases second : b = 1
  · subst b
    rfl
  have big : ¬ b < 2 := by omega
  unfold family
  rw [if_neg top, if_neg second]
  split <;> apply same_eval <;>
    simp [starts, FastRows.radix, FastRows.cap, FastRows.lookup, *]

end Uniform2754.LateProduct.Fast.Box
