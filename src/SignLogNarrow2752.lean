import SignLogTransport2752
import SignNarrow2752

/-! The 398-pass narrowing loop and the lead-in to the seed call lie
in one unchanged interval of the failure-log signer. Check its single
back edge, the fall-through instructions and the stopping ECALL. -/
namespace Alias29.U2752.SignerLog.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1700000

variable {s t : MachineState} {k c : Nat}

private def window (s : MachineState) : Prop :=
  0x1114 ≤ s.pc.toNat ∧ s.pc.toNat ≤ 0x11a0

private def straight : Option Instruction → Bool
  | some (.base (.LUI ..)) | some (.base (.ADDI ..)) | some (.base (.LD ..))
  | some (.base (.SD ..)) | some (.base (.SUB ..)) => true
  | _ => false

private theorem next {i : Instruction} (kind : straight (some i) = true)
    (step : ordinaryStep s i = some t) : t.pc = s.pc + 4 := by
  cases i with
  | base op =>
    cases op <;> try contradiction
    all_goals
      simp only [ordinaryStep] at step
      split at step <;> cases step
      rfl
  | _ => contradiction

private def ins (i : Nat) := match Signer.image.code[69+i]? with
  | some word => decodeInstruction word
  | none => none

private theorem kinds :
    ∀ i : Fin 36, i.val ≠ 15 → i.val ≠ 35 → straight (ins i.val) = true := by
  decide

private theorem inside {i : Instruction} (start : window s)
    (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) : window t := by
  unfold window at start ⊢
  unfold fetch at op
  split at op
  next align =>
    let j := (s.pc.toNat - 0x1114) / 4
    have small : j < 36 := by unfold j; omega
    have pc : s.pc.toNat = 0x1114 + 4*j := by unfold j; omega
    have rel : (s.pc.toNat - 0x1000) / 4 = 69+j := by omega
    rw [rel] at op
    change ins j = some i at op
    by_cases branch : j = 15
    · have b : ins 15 = some (.base (.BNE .x6 .x0 (-32))) := rfl
      rw [branch,b,Option.some.injEq] at op
      subst i
      have here : s.pc = 0x1150 := by apply BitVec.eq_of_toNat_eq; rw [pc,branch]; rfl
      rw [classify_sound (m := .branch .ne .x6 .x0 (-32)) rfl, Micro.exec, here] at step
      split at step <;> cases step
      · exact (show 0x1114 ≤ 4400 ∧ 4400 ≤ 0x11a0 by decide)
      · exact (show 0x1114 ≤ 4436 ∧ 4436 ≤ 0x11a0 by decide)
    by_cases last : j = 35
    · have endp : ins 35 = some (.base .ECALL) := rfl
      rw [last,endp,Option.some.injEq] at op
      subst i
      cases step
    have kind := kinds ⟨j,small⟩ branch last
    change straight (ins j) = true at kind
    rw [op] at kind
    rw [next kind step, BitVec.toNat_add]
    change 0x1114 ≤ (s.pc.toNat + 4) % 2^64 ∧ (s.pc.toNat + 4) % 2^64 ≤ 0x11a0
    clear op kind step
    omega
  next => cases op

theorem before_seed (pc : s.pc = 0x1114 ∨ s.pc = 0x1154)
    (run : Steps Signer.image s k c t) : Steps image s k c t := by
  refine steps window (fun _ _ _ => inside) (fun u hu => fetch_eq u (fun _ => ?_)) ?_ run
  · have idx_bound : idx u.pc < 106 := by unfold window at hu; unfold idx; omega
    exact ⟨by omega, (show ∀ n : Fin 106, n.val ∉ changed by decide) ⟨_,idx_bound⟩⟩
  · unfold window
    rcases pc with h|h <;> rw [h] <;> decide

theorem narrow (pc : s.pc = 0x1114) :
    ∃ t, Steps image s 3589 3589 t ∧ Signer.Narrow.Done s t := by
  obtain ⟨t,run,done⟩ := Signer.Narrow.run pc
  exact ⟨t,before_seed (.inl pc) run,done⟩

#print axioms before_seed
#print axioms narrow
end Alias29.U2752.SignerLog.Startup
