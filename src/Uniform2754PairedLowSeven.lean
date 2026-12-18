import Uniform2754PairedLowQ6Half
import Uniform2754PairedLowSix
import Uniform2754PairedLowCacheEq
import Uniform2754PairedLowQ6Prefix
import Uniform2754PairedLowQ6Check
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Batch Paired Paired.RapidRank _root_.Alias29.PairLite Tape.P1 Tape.P1.Q6M6
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem p6 (u : ℕ) : entry6 u = Tape.result registered u 6 8 false := by
  have mid : Q6M3.edge = sparseRoll registered 16 6 8 3 := lookupEq Q6M3.checked
  have fin : Q6M6.edge = sparseRoll registered 16 6 8 6 := by
    rw [Q6M6.edge,lookupEq Q6M6.checked,Q6M6.base,mid,restartEq] <;> rfl
  rw [entry6,Tape.P1.resume (m:=6) (n:=5) (u:=u) fin (by decide) (by decide),Tape.P1.totalEq]
theorem sixth (k : Fin 3) : LowRow.Upper k 6 (direct k.val 6) := by
  apply LowRow.byTape _ 8
  rw [←p6]
  fin_cases k
  · exact p16
  · exact p32
  · exact p64
def Remaining := ∀ (k : Fin 3) (q : ℕ), 7 ≤ q → q ≤ 28 →
  LowRow.Upper k q (direct k.val q)
theorem afterSix (h : Remaining) : Later := by
  intro k q a b
  by_cases t : q=6
  · subst q; exact sixth k
  exact h k q (by omega) b
theorem early (k : Fin 3) (q : ℕ) (hq : 0 < q) (e : q ≤ 6) :
    LowRow.Upper k q (direct k.val q) := by
  by_cases a : q=6
  · subst q;exact sixth k
  by_cases b : q=5
  · subst q;exact fifth k
  have u := unchanged k ⟨q-1,by omega⟩ (by unfold LowRow.Needs; simp; omega)
  have t : q-1+1=q := by omega
  simp only [t] at u
  rw [u]
  exact LowRow.existing k q hq (by unfold LowRow.Needs;omega)

/-- Use the improved row directly when indicated. No second direct replay of any row. -/
def Beyond (p : LowRow.Table) := ∀ (k : Fin 3) (q : ℕ), 7 ≤ q → q ≤ 28 →
  LowRow.Upper k q (p k.val q)
theorem combine {p : LowRow.Table} (h : Beyond p)
    (eq : ∀ (k : Fin 3) (i : Fin 6), p k.val (i.val+1)=direct k.val (i.val+1)) :
    LowRow.Certified p := by
  intro k i
  by_cases b : i.val+1 ≤ 6
  · rw [eq k ⟨i.val,by omega⟩]
    exact early k _ (by omega) b
  exact h k _ (by omega) (by omega)

theorem payTarget (h : Beyond target) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2510 :=
  targetFits (combine h (by decide +kernel))
theorem payDirect (h : Beyond direct) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2671387045/10^6 :=
  directBound (combine h (by intros;rfl))
#print axioms payTarget
#print axioms payDirect
#print axioms sixth
#print axioms afterSix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
