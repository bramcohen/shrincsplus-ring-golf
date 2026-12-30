import SignLogA5ReloadScan2752

/-! Include the terminal failure in the count of indexed calls.
See SignLogA5Attempts2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (Inventory Update beginAt endAt limitAt bump width)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {d : Height} {c e : ℕ → ℕ} {j n : ℕ}

theorem Spacing.update (f : Spacing d s) (a : Update s t j n) : Spacing d t := by
  apply f.move
  intro i lo hi
  have bound : i < 128 := by have := width d; omega
  exact ⟨congrArg BitVec.toNat (a.first bound),congrArg BitVec.toNat (a.field bound 8 (by decide))⟩

def freeHeads (c : ℕ → ℕ) := 24500 - (c 2 + c 3)

structure Attempt (d : Height) (s : MachineState) (c : ℕ → ℕ) (j : ℕ) : Prop where
  spacing : Spacing d s
  inv : Inventory d s c
  child : j = 2 ∨ j = 3
  room : endAt s j < limitAt s j

theorem Attempt.available (a : Attempt d s c j) : c 2 + c 3 < 24500 := by
  have size : 1 < d.count := by cases d <;> decide
  have l := a.inv.cells 2 (by decide) (by omega)
  have r := a.inv.cells 3 (by decide) (by omega)
  have lc := l.count
  have rc := r.count
  have ls := l.size
  have rs := r.size
  have ll := a.spacing.indexed 2 (.inl rfl)
  have rl := a.spacing.indexed 3 (.inr rfl)
  have room := a.room
  rcases a.child with rfl|rfl <;> omega

theorem Attempt.debit (a : Attempt d s c j) :
    freeHeads (bump c j 1) + 1 = freeHeads c := by
  have lt := a.available
  rcases a.child with rfl|rfl <;> simp [freeHeads,bump] <;> omega

theorem freeHeads.mono (l : c 2 ≤ e 2) (r : c 3 ≤ e 3) : freeHeads e ≤ freeHeads c := by
  unfold freeHeads
  omega

inductive Attempts (d : Height) : (ℕ → ℕ) → ℕ → Prop where
  | finish (c : ℕ → ℕ) : Attempts d c 0
  | skip {c e : ℕ → ℕ} {n : ℕ} (l : c 2 ≤ e 2) (r : c 3 ≤ e 3)
      (tail : Attempts d e n) : Attempts d c n
  | accept {c : ℕ → ℕ} {s : MachineState} {j n : ℕ} (a : Attempt d s c j)
      (tail : Attempts d (bump c j 1) n) : Attempts d c (n+1)
  | fail {c : ℕ → ℕ} {s : MachineState} {j : ℕ} (a : Attempt d s c j) : Attempts d c 1

theorem Attempts.bumpStep {m : ℕ} (tail : Attempts d (bump c j m) n) : Attempts d c n := by
  apply Attempts.skip _ _ tail <;> unfold bump <;> split <;> omega

theorem Attempts.bound (path : Attempts d c n) : n ≤ freeHeads c := by
  induction path with
  | finish => exact Nat.zero_le _
  | skip l r _ ih => exact ih.trans (freeHeads.mono l r)
  | accept a _ ih => rw [← a.debit]; omega
  | fail a => have := a.available; unfold freeHeads; omega

theorem Attempts.cost (path : Attempts d c n) : 2568*n ≤ 62916000 := by
  have lim := path.bound
  unfold freeHeads at lim
  omega

#print axioms Spacing.update
#print axioms Attempt.available
#print axioms Attempt.debit
#print axioms freeHeads.mono
#print axioms Attempts.bumpStep
#print axioms Attempts.bound
#print axioms Attempts.cost
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
