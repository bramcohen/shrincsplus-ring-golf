import SignLogRingCopy2752

/-! Bound the complete short copy using SignRingRow2. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Row2.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge short_run)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {a h : Nat} {p : Word}

private theorem sibling_other (c : Copied .siblings 8288 0 44 s t)
    (away : p.toNat < 0x70060 ∨ 0x70480 ≤ p.toNat) : t.getMem p = s.getMem p := by
  apply c.other
  intro j _ hj d hd e
  have := hd.bounds
  rw [e, dst_nat (by omega) hd] at away
  simp only at away
  omega

private theorem setup_other (s : MachineState) (away : p.toNat < 0x70018 ∨ 0x70030 ≤ p.toNat) :
    copy s 8192 0x70018 p = s.getMem p := by
  apply copy_other
  intro d hd e
  rw [e] at away
  rcases hd with rfl|rfl|rfl <;> exact absurd away (by decide)

/-- From `row2` through the exit of `copyrow`. The ordinary ring routine
must leave an aligned source buffer for the active labels in x19. -/
theorem copy_run (q : Hash) (pc : s.pc = 0x6cf8) (base : s.getReg .x2 = 0x18d0)
    (height : (s.getMem 4376).toNat = h) (lo : 4 ≤ h) (hi : h ≤ 6)
    (work : 0x80000 ≤ (s.getReg .x19).toNat) (aligned : (s.getReg .x19).toNat % 8 = 0)
    (bound : (s.getReg .x19).toNat + 32*(8*2^h) ≤ 2^24) :
    ∃ t, Charge q s t 0 (457+80*2^h) ∧ Output s t h := by
  let a := (s.getReg .x19).toNat
  obtain ⟨init, cur, first⟩ := start_run pc
  obtain ⟨u, sib, last, written⟩ := walk 44 (show Input 8288 44 .siblings from ⟨rfl, rfl⟩) rfl cur
  have state : u.getReg .x2 = 0x18d0 := (written.regs .x2 (by decide)).trans base
  have srcEq : u.getReg .x19 = word a := by
    rw [written.regs .x19 (by decide), word,
      show a = (s.getReg .x19).toNat from rfl, BitVec.ofNat_toNat]
    rfl
  have hu : (u.getMem 4376).toNat = h := by
    rw [sibling_other (p := 4376) written (by decide), first,
      setup_other (p := 4376) _ (by decide), height]
  obtain ⟨middle, cur', owners⟩ := size_run (last.pc.trans (if_neg (by decide))) state hu lo hi srcEq
  have cap := (height_bounds lo hi).2
  have data : Input a (8*2^h) .labels := ⟨work, aligned, bound, cap⟩
  obtain ⟨t, rows, done, copied⟩ := walk (8*2^h) data (by omega) cur'
  have beginRun := charge_short q init (by rw [pc]; decide) (by rw [pc]; decide) (by decide)
  have siblings := charge_walk q 44 (show Input 8288 44 .siblings from ⟨rfl,rfl⟩) rfl cur sib
  have pos : u.pc = 0x6d50 := last.pc.trans (if_neg (by decide))
  have setSize := charge_short q middle (by rw [pos]; decide) (by rw [pos]; decide) (by decide)
  have labels := charge_walk q (8*2^h) data (by omega) cur' rows
  have allSteps : Steps image s (457+80*2^h) (457+80*2^h) t :=
    (((init.trans sib).trans middle).trans rows).of_eq (by omega) (by omega)
  obtain ⟨z,old,out⟩ := Row2.run pc base height lo hi work aligned bound
  rw [same_end old allSteps] at out
  exact ⟨t,(((beginRun.trans siblings).trans setSize).trans labels).weaken (by omega),out⟩

#print axioms sibling_other
#print axioms setup_other
#print axioms copy_run
end Alias29.U2752.Signer.Scan.Row2.LogCharge
