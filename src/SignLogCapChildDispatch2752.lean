import SignLogCapJunction2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.PathWindow (slice slice_at slice_run)
open TopSeek (loc Span)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

variable {l : Tree} {s : MachineState}

theorem partnerDispatch (h : Hash) (pc : s.pc = loc l.seek 38)
    (valid : Span (s.getReg .x20) 32) (deep : s.getReg .x4 ≠ s.getReg .x6) :
    ∃ u, Prefix image h ownerStop s u 4 ∧ u.pc = loc l.seek 39 ∧ u.mem = s.mem ∧
      RegsPreserved [.x1,.x21] s u ∧ u.getReg .x21 = TopSeek.label s (s.getReg .x20) := by
  let z := Site.owner l
  let v := z.enter s
  have callPC : s.pc = z.callPC := pc.trans (by unfold z; cases l <;> rfl)
  have first : Prefix image h ownerStop s v 1 := z.call h callPC
  have x4 : v.getReg .x4 = s.getReg .x4 := rfl
  have x6 : v.getReg .x6 = s.getReg .x6 := rfl
  have x20 : v.getReg .x20 = s.getReg .x20 := rfl
  have use : accessValid (v.getReg .x20 + 24) 4 = true := by
    rw [x20]
    exact valid.load 24 (by decide) (by decide)
  have code : Scan.Placed (slice 0x3c18 Scan.scanWords) :=
    slice_at (by decide) (by decide) (by decide)
  have free : ∀ t : MachineState, (0x3c18 : Word).toNat ≤ t.pc.toNat →
      t.pc.toNat < (0x3c18 : Word).toNat + 4*Scan.scanWords.length → ¬ ownerStop t := by
    intro t lo hi
    have band := And.intro lo hi
    rintro (e|e) <;> rw [e] at band <;> exact absurd band (by decide)
  have run := Scan.deeper (s := v) code rfl use (by rw [x4,x6]; exact deep)
  have last := ((slice_run Scan.scanSite free run).2.sound h).1
  refine ⟨_,first.trans last,?_,rfl,?_,?_⟩
  · change (v.getReg .x1 &&& ~~~1#64) = _
    rw [show v.getReg .x1 = z.callPC + 4 from rfl]
    unfold z
    cases l <;> decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [Scan.tagged,v,enter,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr.1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr.2)]
  · rw [TopSeek.label,TopSeek.word_eq_getWord32 valid.1]
    rfl

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
