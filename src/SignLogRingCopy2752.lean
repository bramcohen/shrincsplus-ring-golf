import SignRingRow2
import SignMenuParameters2752
import SignLogAppend2752

/-! The failure-log signer copies the guard, 44 sibling triples and
the active labels before entering the clear at 0x6d8c. The copy loops
preserve the log between the label and sibling destinations. -/
namespace Alias29.U2752.SignerLog.RingCopy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Stores
open Signer.Scan.Stores.Owner
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 2600000

theorem installed : Row2.Installed image :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def cost (h : Height) := 457 + 80*h.count

theorem costs : (cost .four,cost .five,cost .six) = (1737,3017,5577) := by decide

structure Done (h : Height) (s t : MachineState) : Prop extends Row2.Output s t h.value.toNat where
  height : t.getMem 4376 = h.value
  count : (t.getReg .x26).toNat = h.count

variable {s t : MachineState} {h : Height}

theorem run (pc : s.pc = 0x6cf8) (base : s.getReg .x2 = 0x18d0)
    (ht : s.getMem 4376 = h.value) (work : 0x80000 ≤ (s.getReg .x19).toNat)
    (aligned : (s.getReg .x19).toNat % 8 = 0)
    (bound : (s.getReg .x19).toNat + 32*(8*h.count) ≤ 2^24) :
    ∃ t, Steps image s (cost h) (cost h) t ∧ Done h s t := by
  have hi : h.value.toNat ≤ 6 := by cases h <;> decide
  obtain ⟨t,path,out⟩ := Row2.run_at installed pc base (congrArg BitVec.toNat ht)
    (by cases h <;> decide) hi work aligned bound
  refine ⟨t,path,out,(out.keep hi _ (.inr (.inr (by decide)))).trans ht,?_⟩
  rw [out.owners]
  cases h <;> rfl

variable (r : Done h s t)
include r

theorem Done.params (p : Menu.Parameters s) : Menu.Parameters t := by
  have hi : h.value.toNat ≤ 6 := by cases h <;> decide
  apply p.keep _ (r.keep hi _ (.inr (.inr (by decide))))
  intro a ha
  apply r.other
  intro written
  have := written.bounds (Row2.height_bounds (by cases h <;> decide) hi).2
  omega

theorem Done.log {fs : History Place} (inv : Keys.LogInv fs s) : Keys.LogInv fs t := by
  apply inv.frame
  intro i hi
  apply r.other
  intro written
  have cap : 8*2^h.value.toNat ≤ 512 := by cases h <;> decide
  have := written.bounds cap
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
  omega

#print axioms run
#print axioms Done.params
#print axioms Done.log
end Alias29.U2752.SignerLog.RingCopy
