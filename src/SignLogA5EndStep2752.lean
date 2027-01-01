import SignLogA5HelperStore2752

/-! Commit the accepted indexed child record to both inventories.
See SignLogA5EndStep2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.LogRows
open Stores.Owner.Heap (PairedInventory endAt limitAt bump headPtr)
open Stores.Owner.Lazy (record frame_span frame_nat)
open Alias29.U2752.LogHeads.Append (loaded clobber Accept Outcome)
open Uniform2752.Digest (Place)
open PathWire (words)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {s t u v : MachineState} {d : Height} {j n : ℕ} {c : ℕ → ℕ}
  {q : Word} {xs : List Word} {k : Fin 128}

theorem commitStable (a : AtSave d s j n) (hi : j < 128) :
    StableWords s (committed d s) := by
  have loc := frame_nat hi
  have off : (4 : Word).toNat = 4 := rfl
  have addr : 0x101000 ≤ (alignToDword (s.getReg .x4+4)).toNat ∧
      (alignToDword (s.getReg .x4+4)).toNat < 0x103000 := by
    rw [a.node,alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  have keep (x : Word) (hx : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) :
      (committed d s).getMem x = s.getMem x := by
    change (s.setWord32 (s.getReg .x4+4) ((s.getReg .x8+32).truncate 32)).getMem x = _
    rw [WordMem.setWord32_eq]
    apply MachineState.getMem_setMem_ne
    rintro rfl
    omega
  exact ⟨fun x hx => keep x (by unfold LogCap.OwnerPass.ownerRegion at hx; omega),
    keep _ (by decide),keep _ (by decide),keep _ (by decide)⟩

theorem commitSteps (a : AtSave d s j n) (hi : j < 128) :
    Steps image s 3 3 (committed d s) := by
  have valid := (frame_span hi).load 4 (by decide) (by decide)
  rw [← a.node] at valid
  exact commit_step (commit_at d) a.pc valid a.paid

theorem saveAfter (a : AtAppend d c s j k) (hj : j < 128)
    (out : Outcome (Alias29.U2752.LogHeads.Append.loaded (appending d s)) u q xs 256) (f : HeapOnly s u)
    (paid : s.getReg .x7 = 0) (room : endAt s j < limitAt s j)
    (pc : u.pc = d.seek+576) : AtSave d u j (c j) := by
  have addr : u.getReg .x8 = s.getReg .x8 := out.regs .x8 (by unfold clobber; decide)
  refine ⟨pc,(out.regs .x7 (by unfold clobber; decide)).trans paid,
    (out.regs .x4 (by unfold clobber; decide)).trans a.frame,?_,f.room hj room⟩
  rw [addr,a.addr,record,record,f.update.first hj]

theorem endStep (h : Hash) (p : Place) (inv : PairedInventory d c s t)
    (child : j = 2 ∨ j = 3) (l : AtAppend d c s j k) (r : AtAppend d c t j k)
    (same : headPtr t j = headPtr s j) (room : endAt s j < limitAt s j)
    (paid : s.getReg .x7 = 0) (paid' : t.getReg .x7 = 0)
    (label : words t (t.getReg .x8) = words s (s.getReg .x8))
    (ptr : t.getMem (t.getReg .x8+16) = s.getMem (s.getReg .x8+16))
    (left : HeapOnly s u) (right : HeapOnly t v)
    (out : Appended (Alias29.U2752.LogHeads.Append.loaded (appending d s)) (Alias29.U2752.LogHeads.Append.loaded (appending d t)) u v q xs)
    (ok : Accept s xs 256) (pc : u.pc = d.seek+576) :
    OwnerWalk h p u v (committed d u) (committed d v) 3 ∧
    PairedInventory d (bump c j 1) (committed d u) (committed d v) := by
  have size : 1 < d.count := by cases d <;> decide
  have lo : 1 ≤ j := by omega
  have hi : j < 2*d.count := by omega
  have bound : j < 128 := by omega
  have room' : endAt t j < limitAt t j := by
    rw [inv.finish lo hi,show limitAt t j = limitAt s j from congrArg BitVec.toNat same]
    exact room
  have a := saveAfter l bound out.left left paid room pc
  have b := saveAfter r bound out.right right paid' room' (out.pc.trans pc)
  obtain ⟨w,lu,rv⟩ := out.saved ok
  have keep : CommonWrite s t u v := CommonWrite.store (q := q) (w := w) lu rv
  have addr : t.getReg .x8 = s.getReg .x8 :=
    r.addr.trans ((inv.address lo hi _).trans l.addr.symm)
  rw [addr] at label ptr
  have first : u.getReg .x8 = s.getReg .x8 := out.left.regs .x8 (by unfold clobber; decide)
  have second : v.getReg .x8 = t.getReg .x8 := out.right.regs .x8 (by unfold clobber; decide)
  refine ⟨OwnerWalk.ordinary h p (commitStable a bound) (commitStable b bound)
    (commitSteps a bound) (commitSteps b bound) le_rfl le_rfl ?_ rfl,?_⟩
  · change ¬ Direct.inside Issue.OwnerExit.windows (d.seek+72)
    cases d <;> decide
  · exact (both_saves h (keep.frames left right inv) lo hi a b
      (by rw [first,second,addr]; exact keep.label _ label)
      (by rw [first,second,addr]; exact keep _ ptr)).2.2

#print axioms commitStable
#print axioms commitSteps
#print axioms saveAfter
#print axioms endStep
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
