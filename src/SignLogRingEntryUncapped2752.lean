import SignMenuParameters2752
import SignLogAppend2752

/-! The failure-log signer prepares the 46 metadata records from the
incoming position, bits, caps and digits. Count the two conditional
subtractions at each slot and expose the initial ordinary-row state. -/
namespace Alias29.U2752.SignerLog.RingEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Stores
open Signer.Scan.Stores.RingMeta
open Signer.Scan.Stores.Owner (Height)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

theorem installed : CodeAt image 0x69cc RingMeta.code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def cost (s : MachineState) := 901 + extras s 46

theorem cost_bounds (s : MachineState) : 901 ≤ cost s ∧ cost s ≤ 993 := by
  have := extras_le s 46
  unfold cost
  omega

variable {s t : MachineState} {h : Height}

theorem run (pc : s.pc = 0x69cc) :
    ∃ t, Steps image s (cost s) (cost s) t ∧ Ordinary s t :=
  to_ordinary_at installed pc

theorem log (r : Ordinary s t) {fs : History Place} (inv : Keys.LogInv fs s) :
    Keys.LogInv fs t := by
  apply inv.frame
  intro i hi
  have loc : (BitVec.ofNat 64 (0x58200 + 8*i)).toNat = 0x58200 + 8*i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply r.outside
  · intro eq
    rw [eq,show (4096 : Word).toNat = 4096 from rfl] at loc
    omega
  · intro eq
    rw [eq,show (4112 : Word).toNat = 4112 from rfl] at loc
    omega
  · exact .inr (by omega)

theorem params (r : Ordinary s t) (p : Menu.Parameters s) : Menu.Parameters t := by
  apply p.keep _ (r.outside 5120 (by decide) (by decide) (.inl (by decide)))
  intro a hi
  apply r.outside _ _ _ (.inr (by omega)) <;> rintro rfl <;> exact absurd hi (by decide)

theorem ready (pc : s.pc = 0x69cc) (base : s.getReg .x2 = 0x18d0)
    (ht : s.getMem 4376 = h.value) (p : Menu.Parameters s) :
    ∃ t, Steps image s (cost s) (cost s) t ∧ Ordinary s t ∧
      RingRows.Start h.value.toNat 45 t ∧
      RingRows.blocks t h.value.toNat 44 = RingRows.price h.value.toNat 44 ∧
      Menu.Parameters t ∧ (∀ {fs : History Place}, Keys.LogInv fs s → Keys.LogInv fs t) := by
  obtain ⟨t,path,r⟩ := run pc
  exact ⟨t,path,r,RingRows.start_of_ordinary r base (congrArg BitVec.toNat ht)
    (by cases h <;> decide) (by cases h <;> decide),
    RingRows.blocks_of_ordinary r p.caps 44 le_rfl,params r p,fun inv => log r inv⟩

#print axioms cost_bounds
#print axioms run
#print axioms ready
end Alias29.U2752.SignerLog.RingEntry
