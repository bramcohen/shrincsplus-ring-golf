import VerifierPathMetadata
import VerifierPathFirst

/-! Pass the cursor from a completed path into the draw's save word,
and restore it at the following tree. The intervening code must
preserve that word and the unpacked records. -/
namespace Alias29.U2752.Verifier.PathBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev saveCursor.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.c 0x1000#64) }, [(⟨none, 0x1130#64⟩, (.reg .x24))], []⟩, (.c 0x2004#64), .fuel, 2, 2⟩
theorem saveCursor : (symRun {} (draw.take 2) 8188 2) = some saveCursor.res := by rfl

variable {s t u v : MachineState} {k l : Fin 4} {sig : Wire.Sig2752 k}

private theorem keep_table (tab : Parent.Loaded s sig)
    (mem : ∀ w : Word, 0x5000 ≤ w.toNat → w.toNat < 0x5480 → t.getMem w = s.getMem w) :
    Parent.Loaded t sig := by
  intro j
  have eq (y : Word) (b : y.toNat ≤ 24) :
      t.getMem (Combine.slot 0x5000 j.val + y) = s.getMem (Combine.slot 0x5000 j.val + y) := by
    apply mem
    all_goals rw [Combine.slot, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have first := eq 0#64 (by decide)
  rw [BitVec.add_zero] at first
  rw [Combine.record, first, eq 8 (by decide), eq 16 (by decide), eq 24 (by decide)]
  exact tab j

structure Saved (s u : MachineState) (k l : Fin 4) : Prop where
  pc : u.pc = 8196
  ptr : u.getMem 4400 = cursor k l.succ
  mem : ∀ w, w ≠ 4400 → u.getMem w = s.getMem w

theorem Draw.save (d : Draw sig l t s) :
    ∃ u, Steps image s 2 2 u ∧ Saved s u k l := by
  have code : CodeAt image 8188 (draw.take 2) := CodeAt.sub Order.drawAt 0 2 (by decide)
  have run := symRun_sound saveCursor code s (Parent.Drawn.frame d).1 trivial
  refine ⟨_, run, rfl, d.cursor_eq.1, ?_⟩
  intro w hw
  change (if w = (4400 : Word) then s.getReg .x24 else s.getMem w) = _
  exact if_neg hw

/-- Import the position from the digest metadata and the cursor from
the actual save. The preservation assumptions concern the code between
draw and tree, which includes the chain computation and leaf hash. -/
theorem at_tree {a : Accepted} {sig : Wire.Sig2752 (profile a)} {z m : MachineState}
    (d : Draw sig l t s) (save : Saved s u (profile a) l) (digits : RingDigits.AtUnpack z m a)
    (pc : v.pc = 11008) (ctrl : v.getReg .x4 = s.getReg .x4)
    (layer : v.getReg .x23 = s.getReg .x23)
    (leaf : v.getReg .x26 = m.getMem (BitVec.ofNat 64 (4328+8*l.val)))
    (keep : v.getMem 4400 = u.getMem 4400)
    (tab : ∀ w : Word, 0x5000 ≤ w.toNat → w.toNat < 0x5480 → v.getMem w = u.getMem w)
    (constants : Row v l) : Tree v sig l := by
  obtain ⟨_, level, row, _⟩ := Parent.Drawn.frame d
  refine ⟨pc, keep_table d.cursor_eq.2 ?_, keep.trans save.ptr, ctrl.trans row, ?_, constants, ?_⟩
  · intro w lo hi
    exact (tab w lo hi).trans (save.mem w (by rintro rfl; exact absurd lo (by decide)))
  · rw [layer, level]
  · rw [leaf, (metadata digits).2.2 l]
    exact selected _ _

structure AtReader (s v : MachineState) (sig : Wire.Sig2752 k) (l : Fin 4) : Prop where
  ready : Parent.Ready v sig (start k l.succ) (repeats k l.succ)
  pc : v.pc = 11264
  layer : (v.getReg .x23).toNat = l.val
  control : v.getReg .x4 = Order.row l.val
  mem : ∀ w : Word, w.toNat < 4096 ∨ 4192 ≤ w.toNat → v.getMem w = s.getMem w

theorem reader_state (tree : Tree s sig l) (p : Prepared s t k l)
    {a : BitVec 256} (f : First t v a) : AtReader s v sig l := by
  have mem (w : Word) (hw : w.toNat < 4096 ∨ 4192 ≤ w.toNat) :
      v.getMem w = s.getMem w := (f.mem w hw).trans (p.mem w)
  refine ⟨⟨.inr f.pc, keep_table tree.tab (fun w lo _ => mem w (by omega)), f.ptr.trans p.ptr,
    room _ _, ?_⟩, f.pc, ?_, f.control.trans p.control, mem⟩
  · have bound := (parameters l).2.2.2
    have eq := (heights k).2 l
    rw [f.height, f.bound, p.bound, BitVec.toNat_add, p.depth, show (1 : Word).toNat = 1 by rfl,
      Nat.mod_eq_of_lt (by omega)]
    exact eq
  · rw [f.layer, p.layer]

theorem Tree.enter (tree : Tree s sig l) :
    Segment image (fun v => AtReader s v sig l) s 1 (setupCost k l + 48) := by
  obtain ⟨t, steps, prepared⟩ := tree.setup
  refine .steps steps ((first prepared.pc).bind (b' := 0) (o' := 0) ?_)
  rintro _ ⟨_, f⟩
  exact .next (reader_state tree prepared f)

#print axioms Draw.save
#print axioms at_tree
#print axioms Tree.enter
end Alias29.U2752.Verifier.PathBudget
