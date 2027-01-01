import SignLogRingClear2752

/-! See docs/reduction/LogCapOwnerStart2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.SignerLog.Scan.TargetStages (Metadata metadata_run)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] price

def SideWord (x : Word) : Prop :=
  x.toNat = 16 ∨ x.toNat = 24 ∨ (0x58200 ≤ x.toNat ∧ x.toNat < 0x582d8)

def SideFrame (s t : MachineState) : Prop :=
  ∀ x, SideWord x → t.getMem x = s.getMem x

variable {s v u t : MachineState} {h : Hash} {d k : ℕ}

theorem side_copy (hi : d ≤ 6) (pre : Metadata h s v k) (frame : Frame v u)
    (out : Row2.Output u t d) : SideFrame s t := by
  have cap : 8*2^d ≤ 512 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hi
    omega
  intro x hx
  unfold SideWord at hx
  have before := pre.data.outside x (by rintro rfl; exact absurd hx (by decide))
    (by rintro rfl; exact absurd hx (by decide)) (by omega)
  refine (out.other x ?_).trans ((frame x (by unfold Safe; omega)).trans before)
  intro written
  have := written.bounds cap
  omega

theorem to_clear_side (h : Hash) (pc : s.pc = 0x69cc) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) (data : Caps s) :
    ∃ t, Charge h s t (price d 44) 32853187 ∧ AtClear d s t ∧ SideFrame s t := by
  obtain ⟨v,k,pre⟩ := metadata_run pc h
  have r := pre.data
  obtain ⟨u,rows,here,out,frame⟩ := descend h 44 (by decide) (initial r state ht lo hi) r.entry
  rw [blocks_price r data 44 le_rfl] at rows
  obtain ⟨t,run,clear,copy⟩ := after_rows h lo hi pre rows here out frame
  exact ⟨t,run,clear,side_copy hi pre frame copy⟩

#print axioms side_copy
#print axioms to_clear_side
end Alias29.U2752.Signer.Scan.RingRows.LogCharge
