import Uniform2754IncompleteD1SevenLimit
import Uniform2754IncompleteD1SeedSplit
import Uniform2754IncompleteD1SeedPair

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (foldNat)
open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

abbrev SevenBook := ℕ → ℕ → ℕ → ℕ

structure SevenReady (r : Row) (book : SevenBook) : Prop where
  plain : ∀ j ≤ r.lanes, ∀ a ≤ 4, book j 0 a = sevenKernel r (quietState 0 j 0 []) a
  marked : ∀ j ≤ r.lanes, j ≤ 3 → ∀ a ≤ 4, book j 1 a = sevenKernel r (quietState 0 j 1 []) a
  wait : ∀ j ≤ r.lanes, ∀ a ≤ 4, book j 2 a = sevenKernel r ⟨j,0,true,8,7,{}⟩ a

def sevenRead (book : SevenBook) (j mode c b x : ℕ) :=
  if c ≤ b ∧ b-c ≤ 4 then x * book j mode (b-c) else 0

def sevenIdle (r : Row) (book : SevenBook) (w c j b : ℕ) :=
  sevenRead book j 0 c b (seedPlain r w c j) +
  sevenRead book j 1 c b (seedDiag r w c j)

def sevenWait (r : Row) (book : SevenBook) (w c j b : ℕ) :=
  sevenRead book j 2 (c+2) b (digit w (c+2) (seedPair r w j))

def sevenTotal (r : Row) (book : SevenBook) (w b : ℕ) :=
  foldNat (fun c => foldNat (fun j =>
    sevenIdle r book w c j b * 2^96 + sevenWait r book w c j b)
      (r.lanes+1)) (r.lanes+1)

def sevenPrice (r : Row) (book : SevenBook) (w : ℕ) (z : ℕ × ℕ) :=
  if min z.1 1 = z.2 then
    ceilDiv (sevenTotal r book w z.1) (2^470 * (r.lanes-z.1).factorial * r.lanes.factorial)
  else 0

theorem sevenReadEq {r : Row} {book : SevenBook} {j mode : ℕ} {s : State}
    (c b x : ℕ) (ok : x ≠ 0 → ∀ a ≤ 4, book j mode a = sevenKernel r s a) :
    sevenRead book j mode c b x =
      if c ≤ b then x * sevenKernel r s (b-c) else 0 := by
  by_cases zero : x = 0
  · simp [sevenRead,zero]
  by_cases le : b-c ≤ 4
  · simp [sevenRead,le,ok zero _ le]
  simp [sevenRead,le,sevenLimit r s _ (by omega : 4 < b-c)]

#print axioms sevenReadEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
