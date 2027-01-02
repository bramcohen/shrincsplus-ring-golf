import VerifierParentBranch

/-! The HASH buffers are disjoint from all 36 path records. Track the
reader's cursor and remaining height across a taken or untaken jump. -/
namespace Alias29.U2752.Verifier.Parent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Wire (pathMod)
set_option autoImplicit false

variable {k : Fin 4} {sig : Wire.Sig2752 k} {s t u : MachineState}
  {i : Fin 36} {n : ℕ} {a : BitVec 256}

theorem Frame.trans (f : Frame s t) (g : Frame t u) : Frame s u :=
  ⟨f.regs.trans g.regs (fun _ h => h) (fun _ h => h),
    fun w hw => (g.mem w hw).trans (f.mem w hw)⟩

/-- These are the two equalities from Combine.Done.path_field for
each unpacked slot. The current node is independent of this memory. -/
def Loaded (s : MachineState) (sig : Wire.Sig2752 k) : Prop :=
  ∀ j : Fin 36, Combine.record s (Combine.slot 0x5000 j.val) =
    (Wire.fields sig).getD (144+j.val) 0 ∧
    (s.getMem (Combine.slot 0x5000 j.val + 24)).toNat = pathMod k j

theorem Loaded.entry (tab : Loaded s sig) (ptr : s.getReg .x24 = Combine.slot 0x5000 i.val) :
    Sibling.Entry s k i (sig.path i).val :=
  Sibling.Entry.of_record sig ptr (tab i).1 (tab i).2

private theorem Frame.slot (f : Frame s t) (j : Fin 36) (off : Word) (small : off.toNat ≤ 24) :
    t.getMem (Combine.slot 0x5000 j.val + off) = s.getMem (Combine.slot 0x5000 j.val + off) := by
  apply f.mem
  right
  rw [Combine.slot, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Loaded.keep (tab : Loaded s sig) (f : Frame s t) : Loaded t sig := by
  intro j
  have base := f.slot j 0#64 (by decide)
  rw [BitVec.add_zero] at base
  rw [Combine.record, base, f.slot j 8 (by decide), f.slot j 16 (by decide),
    f.slot j 24 (by decide)]
  exact tab j

structure Ready (s : MachineState) (sig : Wire.Sig2752 k) (i : Fin 36) (n : ℕ) : Prop where
  site : Site s.pc
  tab : Loaded s sig
  ptr : s.getReg .x24 = Combine.slot 0x5000 i.val
  room : i.val + n ≤ 36
  depth : (s.getReg .x28).toNat + n = (s.getReg .x25).toNat

theorem Ready.entry (r : Ready s sig i n) : Sibling.Entry s k i (sig.path i).val :=
  r.tab.entry r.ptr

theorem Done.cursor (d : Done s t a) (ptr : s.getReg .x24 = Combine.slot 0x5000 i.val) :
    t.getReg .x24 = Combine.slot 0x5000 (i.val + 1) := by
  rw [d.next, ptr, Combine.slot, Combine.slot, Nat.mul_succ, ← Nat.add_assoc,
    BitVec.ofNat_add (0x5000 + 32*i.val) 32]
  rfl

theorem Ready.depth_after (r : Ready s sig i (n+1)) (d : Done s t a) :
    (t.getReg .x28).toNat + n = (t.getReg .x25).toNat := by
  have := r.depth
  have := (s.getReg .x25).isLt
  rw [d.height, d.regs .x25 (by decide), BitVec.toNat_add, show (1 : Word).toNat = 1 by rfl]
  omega

theorem Ready.branch (r : Ready s sig i (n+1)) (d : Done s t a) :
    t.pc = if n = 0 then s.pc + 432 else s.pc := by
  have h := r.depth_after d
  rw [d.pc, nextPC, ← d.height, ← d.regs .x25 (by decide)]
  split_ifs <;> first | rfl | omega

theorem successor (room : i.val + (n+2) ≤ 36) : (i + 1).val = i.val + 1 := by
  rw [Fin.val_add, show (1 : Fin 36).val = 1 by rfl, Nat.mod_eq_of_lt (by omega)]

/-- When a second iteration remains, establish the entire input to
the reader, including the next wire field and modulus. -/
theorem Ready.repeat (r : Ready s sig i (n+2)) (d : Done s t a) :
    t.pc = s.pc ∧ Ready t sig (i+1) (n+1) := by
  have pc : t.pc = s.pc := by rw [r.branch d, if_neg (by omega)]
  refine ⟨pc, pc.symm ▸ r.site, r.tab.keep d.toFrame, ?_, ?_, r.depth_after d⟩
  · rw [successor r.room]
    exact d.cursor r.ptr
  · rw [successor r.room]
    have := r.room
    omega

end Alias29.U2752.Verifier.Parent
