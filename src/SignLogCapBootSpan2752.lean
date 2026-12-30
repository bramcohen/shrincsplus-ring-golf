import SignSaveTop
import SignTopTokens
import SignCounts2752
import SignSeed2752
import SignLogCapBootFront2752

/-! Carry the salt pad and owner buffers through the capped scan suffix.
See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open SignerLog.Scan.TargetStages (startup)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def BootSpan (entry s : MachineState) : Prop :=
  ∀ x : Word, 0x70010 ≤ x.toNat → x.toNat < 0x710e0 → s.getMem x = entry.getMem x

theorem BootSpan.pads {sk : SecretKey} {m : Message} {s : MachineState}
    (span : BootSpan (tailEntry sk m) s) : PadZero s := by
  intro x hx
  have := hx.bounds
  refine (span x (by omega) (by omega)).trans ?_
  have base : dataBase (SignerLog.sub.image .sign) = 0xff6000 := SignerLog.base_eq
  have len : (SignerLog.sub.image .sign).data.length = 40960 := Signer.data_length
  exact ShrincsGolfCandidate.S2795.Machine.Base.initialState_sign_getMem_zero
    SignerLog.sub (sk,m) x rfl rfl (by omega) (by rw [base]; omega) (by rw [base,len]; decide)

/-- The memory facts of the five successive blocks after the top return. -/
theorem BootSpan.after_top {entry tree copied split counted narrow boot : MachineState}
    {src : Nat → Word} {p : Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node}
    {h : Hash} (span : BootSpan entry tree)
    (copy : Signer.SaveTop.Done (tree.setPC 0x1018) copied src)
    (tokens : Signer.TopTokens.Exit copied split p)
    (counts : Signer.Counts.Done split counted)
    (keep : ∀ x : Word, x.toNat < 160256 ∨ 163440 ≤ x.toNat →
      narrow.getMem x = counted.getMem x)
    (seed : Signer.Scan.Seed.Ready entry h narrow boot) : BootSpan entry boot := by
  intro x lo hi
  have saved : copied.getMem x = tree.getMem x := copy.frame x (by omega)
  exact (seed.high x (by omega)).trans ((keep x (by omega)).trans
    ((counts.frame x (by omega)).trans ((tokens.frame x (by omega)).trans
      (saved.trans (span x lo hi)))))

theorem BootSpan.first {entry s : MachineState} (span : BootSpan entry s) :
    BootSpan entry (firstScan s) := by
  intro x lo hi
  exact (first_mem s x (by omega)).trans (span x lo hi)

theorem startup_eq_first {sk : SecretKey} {m : Message} {h : Hash}
    (order : bootStop (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ CYCLE_LIMIT)
    (state : (evalWithAnswerFn h (bothRun sk m)).1.getReg .x2 = 0x18d0)
    (ix : (evalWithAnswerFn h (bothRun sk m)).1.getMem 0x18d0 = 0)
    (paid : (evalWithAnswerFn h (bothRun sk m)).1.getMem 0x18d8 = 0) :
    evalWithAnswerFn h (startup sk m) = firstScan (evalWithAnswerFn h (bothRun sk m)).1 := by
  obtain ⟨eq,_⟩ := boot_before_scan order (by omega)
  have start := (startup_first order room (by rw [eq]; exact state)
    (by rw [eq]; exact ix) (by rw [eq]; exact paid)).1
  exact start.trans (congrArg firstScan eq)

#print axioms BootSpan.pads
#print axioms BootSpan.after_top
#print axioms BootSpan.first
#print axioms startup_eq_first
end Alias29.U2752.LogCap
