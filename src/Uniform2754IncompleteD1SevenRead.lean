import Uniform2754IncompleteD1SevenBook
import Uniform2754IncompleteD1SevenTail
import Uniform2754IncompleteD1SevenRatio

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false
set_option exponentiation.threshold 512

theorem sevenReadScale {r : Row} {book : SevenBook} {j mode b : ℕ}
    (hl : r.last = 7) (hb : b ≤ r.lanes) (s : State)
    (flags : s.flags = 8) (group : s.group = 7)
    (size : s.marks.active.length ≤ s.center) (hi : s.center ≤ 28)
    (h x : ℕ) (ok : x ≠ 0 → ∀ a ≤ 4, book j mode a = sevenKernel r (youngBase s) a) :
    (x : ℚ) * sevenTail r (b,h) s / ((r.lanes-s.count).factorial : ℚ) =
      ((if min b 1 = h then sevenRead book j mode s.count b x else 0 : ℕ) : ℚ) /
        2^346 / ((r.lanes-b).factorial : ℚ) := by
  rw [sevenTailEq hl (b,h) s flags group size hi,sevenScale _ _ _ _ hb,sevenReadEq _ _ _ ok]
  by_cases good : min b 1 = h <;> simp [good]

theorem sevenIdleScale {r : Row} {book : SevenBook} {j b : ℕ}
    (ready : SevenReady r book) (hl : r.last = 7) (hq : r.lanes ≤ 28)
    (hj : j ≤ r.lanes) (hb : b ≤ r.lanes) (w c h : ℕ) :
    seedIdlePay r w c j (sevenTail r (b,h)) / ((r.lanes-c).factorial : ℚ) =
      ((if min b 1 = h then sevenIdle r book w c j b else 0 : ℕ) : ℚ) /
        2^346 / ((r.lanes-b).factorial : ℚ) := by
  have item (m : ℕ) (x : ℕ)
      (ok : x ≠ 0 → ∀ a ≤ 4, book j m a = sevenKernel r (quietState 0 j m []) a) :
      (x : ℚ) * sevenTail r (b,h) (quietState c j m []) / ((r.lanes-c).factorial : ℚ) =
        ((if min b 1 = h then sevenRead book j m c b x else 0 : ℕ) : ℚ) /
          2^346 / ((r.lanes-b).factorial : ℚ) :=
    sevenReadScale hl hb (quietState c j m []) rfl rfl
      (by simp only [quietState,quietActive]; split <;> simp) (hj.trans hq) h x ok
  rw [seedIdlePay,add_div,item 0 _ (fun _ => ready.plain j hj),item 1 _ (by
    intro ne
    exact ready.marked j hj (by by_contra gt; simp [seedDiag,gt] at ne))]
  by_cases good : min b 1 = h <;> simp [good,sevenIdle,add_div]

#print axioms sevenIdleScale
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
