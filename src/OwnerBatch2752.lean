import OwnerBatchEntry2752

/-! Second-pass dispatch, tip emission and stable filtering at the
three owner and three lower signer tree addresses. -/
namespace Alias29.U2752.OwnerBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open TopBatch
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

variable {b : Word} {i f a n d : Nat} {s t : MachineState}

theorem combine_pc (b : Word) (i : Nat) :
    combine (tipBase b i) = loc b (i+79) := shift 18

theorem filter_pc (b : Word) (i : Nat) :
    atPC (filterBase b i) 51 = loc b (i+127) := shift 51

theorem finish_list (h : Site b i) (pc : s.pc = loc b (i+60))
    (mode : s.getReg .x7 ≠ 0) (m : Meta s f) :
    ∃ t, Steps Signer.image s 5 5 t ∧
      t.pc = (if read s (f+16) = 0 then loc b (i+69) else loc b (i+79)) ∧
      t.getReg .x8 = w (read s (f+16)) ∧ RegsPreserved [.x8] s t ∧
      t.mem = (completed s f).mem ∧ read t (f+44) = read s (f+4) := by
  rw [← combine_pc,show loc b (i+69) = atPC (tipBase b i) 8 from (shift 8).symm]
  exact (tip_site h).finish_list pc mode m

theorem internal (h : Site b i) (pc : s.pc = loc b (i+60))
    (mode : s.getReg .x7 ≠ 0) (m : Meta s f) (left : read s (f+16) ≠ 0) :
    ∃ t, Steps Signer.image s 5 5 t ∧ t.pc = loc b (i+79) ∧
      t.getReg .x8 = w (read s (f+16)) ∧ RegsPreserved [.x8] s t ∧
      t.mem = (completed s f).mem ∧ read t (f+44) = read s (f+4) := by
  simpa only [if_neg left] using finish_list h pc mode m

theorem emit_all (h : Site b i) (pc : s.pc = loc b (i+60))
    (mode : s.getReg .x7 ≠ 0) (tip : Tip s f a n d) :
    ∃ t, Steps Signer.image s (11+5*n) (11+5*n) t ∧
      t.pc = loc b (i+127) ∧ Emitted s t f a n d := by
  rw [← filter_pc]
  exact (tip_site h).emit_all pc mode tip

/-- A root needs no list, pointer or flag hypotheses. -/
theorem root_miss (h : Site b i) (pc : s.pc = loc b (i+127))
    (root : s.getReg .x4 = s.getReg .x6) :
    Steps Signer.image s 1 1 (s.setPC (loc b (i+199))) := by
  rw [← filter_pc] at pc
  simpa only [if_pos root] using (filter_site h).test s pc

theorem root_return (h : Site b i) (pc : s.pc = loc b (i+127))
    (root : s.getReg .x4 = s.getReg .x6) (valid : accessValid (s.getReg .x3) 8 = true) :
    ∃ t, Steps Signer.image s 4 4 t ∧ Refused s t := by
  have a := root_miss h pc root
  obtain ⟨u,r,out⟩ := miss_return (s := s.setPC (loc b (i+199))) h rfl valid
  exact ⟨u,a.trans r,out.pc,out.link,out.zero,fun x h => (out.regs x h).trans
    MachineState.getReg_setPC,out.mem⟩

/-- Nonroot filtering, including USED and the transfer to the next frame. -/
theorem filter_run (h : Site b i) (pc : s.pc = loc b (i+127))
    (root : s.getReg .x4 ≠ s.getReg .x6) (base : s.getReg .x4 = w f)
    (lo : 64 ≤ f) (hal : f % 4 = 0) (away : f+56 ≤ d)
    (out : read s (f+48) = d) (al : d % 4 = 0)
    {xs : Items} (input : Listed s d d xs) (used : read s (f+52) = d + 4*xs.length)
    (bound : d + 4*xs.length ≤ 2^24) :
    let cost := 4 + price xs + endCost f (s.getReg .x6)
    ∃ t, Steps Signer.image s cost cost t ∧ FilteredAt (loc b (i+79)) b s t f d xs := by
  rw [← filter_pc] at pc
  rw [← combine_pc]
  exact (filter_site h).run pc root base lo hal away out al input used bound

theorem finish_tip (h : Site b i) (pc : s.pc = loc b (i+60))
    (mode : s.getReg .x7 ≠ 0) (tip : Tip s f a n d) :
    ∃ t, Steps Signer.image s (tipCost s f a n) (tipCost s f a n) t ∧
      FinishedAt (loc b (i+79)) b s t f a n d := by
  rw [← combine_pc]
  exact (tip_site h).finish_tip (filter_site h) pc mode tip

theorem tip_bound (s : MachineState) (f a n : Nat) :
    tipCost s f a n ≤ 21 + 13*n := by
  have le := survivors_length (tipItems s a n)
  rw [item_count] at le
  unfold tipCost endCost
  split <;> omega

theorem filter_bound (s : MachineState) (f : Nat) (xs : Items) :
    4 + price xs + endCost f (s.getReg .x6) ≤ 10 + 8*xs.length := by
  have le := survivors_length xs
  unfold price endCost
  split <;> omega

end Alias29.U2752.OwnerBatch
