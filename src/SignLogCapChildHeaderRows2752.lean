import SignLogCapChildHeaderStore2752
import SignLogOwnerRows2752
import SignLogCapChildJoin2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension", step 3. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {H d k j i : Nat} {s t : MachineState}

def HeaderSetup (code : Code) (H d : Nat) : Prop :=
  match symRun {} code 0x1000 code.length with
  | none => False
  | some r => r.st.regs.r18 = .c (atByte (6*2^8+(H-1-d)*2^28)) ∧
      r.st.regs.r19 = .c (atByte (2^16))

theorem Effect.headerSetup {code : Code} (a : Effect code s t) (f : HeaderSetup code H d) :
    t.getReg .x18 = atByte (6*2^8+(H-1-d)*2^28) ∧ t.getReg .x19 = atByte (2^16) := by
  obtain ⟨r,run,eq⟩ := a
  rw [HeaderSetup,run] at f
  rw [eq]
  simp only [SymState.toState_getReg,RegFile.get,f.1,f.2,E.eval,and_self]

def HeaderChecks : List Row → Nat → Nat → Nat → Prop
  | [],H,d,_ => H ≤ d
  | r::rs,H,d,i => (d < H → r.leaf = false ∧ HeaderSetup r.setup H d ∧ HeaderGuard (2*i)) ∧
      HeaderChecks rs H (d+1) (2*i)

theorem LogRows.headerChecks (h : Height) : HeaderChecks (LogRows.rows h) h.value.toNat 0 1 := by
  cases h <;> repeat' refine And.intro (fun lt => ?_) ?_
  all_goals first
    | exact ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    | exact False.elim (by revert lt; decide)
    | rw [HeaderChecks]; decide

theorem RowsTrace.header {rs : List Row} {cs : List Nat} (trace : RowsTrace rs i s t)
    (valid : Schedule rs cs i) (checks : HeaderChecks rs H d i)
    (idx : i = 2^d) (pos : 0 < i) (heap : s.getReg .x13 = 0x101000)
    (id : cs ≠ [] → s.getReg .x14 = 0) (lo : d ≤ k) (hi : k < H)
    (first : 2^k ≤ j) (last : j < 2*2^k) :
    t.getMem (framePtr j+32) = joinHeader H k j := by
  induction trace generalizing cs d with
  | nil => rw [HeaderChecks] at checks; omega
  | @cons i s v w t r rs prep walk rest ih =>
    cases cs with
    | nil => exact False.elim valid
    | cons c cs =>
      rw [Schedule] at valid
      rw [HeaderChecks] at checks
      obtain ⟨setup,guard,_,valid⟩ := valid
      obtain ⟨_,_,_,base,owner,b,tags⟩ := prep.layout setup
      obtain ⟨internal,init,steady⟩ := checks.1 (by omega)
      have changed := (walk.installed guard (base.trans heap) b tags).1
      have next : cs ≠ [] → w.getReg .x14 = 0 :=
        fun _ => (changed.number internal).trans (owner.trans (id (by simp)))
      have fixed := changed.base.trans (base.trans heap)
      by_cases same : d = k
      · subst k
        have prior := (rest.installed valid (by omega) fixed next).1
        obtain ⟨hdr,inc⟩ := prep.headerSetup init
        rw [internal] at walk guard
        have eq := walk.headerAt guard steady (base.trans heap) b tags inc
          (show j-i < i by omega)
        rw [show i+(j-i) = j by omega,hdr,atByte,atByte,← BitVec.ofNat_add,idx] at eq
        exact (prior.headerWord (by omega)).trans eq
      · exact ih valid checks.2 (by rw [idx,pow_succ,Nat.mul_comm]) (by omega) fixed next (by omega)

end Alias29.U2752.Signer.Scan.Stores.Owner
