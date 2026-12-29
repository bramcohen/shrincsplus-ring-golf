import Top2752ScanTipEnd

/-!
# Keygen from the leaf return to the first seek

This file proves the setup from 0x1158 to the seek at 0x137c in the 2752-byte image,
before the first tip. It assumes the leaf routine returned with the saved link, index
and 412 triples. The leaf phase, first pass and recovery are separate obligations.

`initialSeek` adds x28 and the OUT, USED and STOP pointers of every installed frame to
`seekAt`. `keygen_initial_seek` establishes it with at most 60924 ordinary cycles.
`leaves_seek` appends that segment to a simulation of `Top.leaves`, without charging blocks.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

/-- The heap installer leaves each output list empty, with space for one pointer per slot. -/
theorem output_of_fields {m : MachineState} {i : Nat} (hi : i < 824)
    (f : HT3.Frames.Fields i m) :
    half m (frameAt i 48) 0 = outAt i ∧ half m (frameAt i 48) 1 = outAt i ∧
    half m (frameAt i 56) 0 = outAt i + 4 * HT3.Frames.capacity i := by
  have rd (off k : Nat) (ho : off < 64) (ha : off % 8 = 0) (hk : k < 2) :
      half m (frameAt i off) k =
        (m.getWord32 (addr i + BitVec.ofNat 64 (off + 4 * k))).toNat := by
    have al : (frameAt i off).toNat % 8 = 0 := by rw [frame_nat hi ho]; omega
    rw [half, ← word_k m _ al k hk, frameAt, BitVec.add_assoc, BitVec.ofNat_add]
  have a : half m (frameAt i 48) 0 = (m.getWord32 (addr i + 48)).toNat :=
    rd 48 0 (by decide) (by decide) (by decide)
  have b : half m (frameAt i 48) 1 = (m.getWord32 (addr i + 52)).toNat :=
    rd 48 1 (by decide) (by decide) (by decide)
  have c : half m (frameAt i 56) 0 = (m.getWord32 (addr i + 56)).toNat :=
    rd 56 0 (by decide) (by decide) (by decide)
  have bound := (out_facts i hi).2.2.2.1
  have tr (x : Word) (h : x.toNat < 2^32) : (x.truncate 32).toNat = x.toNat := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
  have out : ((HT3.Frames.output i (lists i)).truncate 32).toNat = outAt i :=
    tr _ (by change outAt i < 2^32; omega)
  have stop : (HT3.Frames.stop i (lists i)).toNat = outAt i + 4 * HT3.Frames.capacity i := by
    rw [HT3.Frames.stop, BitVec.toNat_add, BitVec.toNat_shiftLeft, HT3.Frames.w,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : HT3.Frames.capacity i < 2^64),
      Nat.shiftLeft_eq, show (2 : Nat)^2 = 4 from rfl,
      Nat.mod_eq_of_lt (by omega : HT3.Frames.capacity i * 4 < 2^64), ← outAt,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [a, b, c, f.out, f.used, f.stop, out, tr _ (by rw [stop]; omega), stop]
  exact ⟨rfl, rfl, rfl⟩

private theorem init_twins : ∀ S : Shape, (St.init S).twins = false
  | .tip _ => rfl
  | .join _ l r => by
    rw [St.init, St.twins, init_twins l, init_twins r]
    rfl

/-- The input to the first pass, including the register and pointers needed on retry. -/
def initialSeek (ls : List Leaf) (z : MachineState) : Prop :=
  seekAt ls z ∧ z.getReg .x28 = addr 823 ∧
    ∀ i, 1 ≤ i → i < 824 →
      half z (frameAt i 48) 0 = outAt i ∧ half z (frameAt i 48) 1 = outAt i ∧
      half z (frameAt i 56) 0 = outAt i + 4 * HT3.Frames.capacity i

/-- Execute the packet setup and install all 823 frames. Stop before the first tip. -/
theorem keygen_initial_seek {s : MachineState} (ls : List Leaf)
    (pc : s.pc = 0x1158) (link : s.getMem 0xb2000 = 0x1020) (index : s.getMem 0xb2008 = 0)
    (leaves : ∀ i, i < 412 → Signer.HT3Marks.Triple s i ((triples ls).getD i default)) :
    ∃ z k c, Steps Keygen.Image2752.image s k c z ∧ k ≤ c ∧ c ≤ 60924 ∧ initialSeek ls z := by
  obtain ⟨u, setup, p⟩ := TopCall.keygen.ports pc
  obtain ⟨z, k, c, install, kc, limit, e⟩ := HT3.Frames.keygen p.pc
  have fields := e.heap.readback
  have ports : TopHash.Ports z :=
    ⟨(e.kept .x5 (by decide)).trans p.mode, (e.kept .x10 (by decide)).trans p.src,
      (e.kept .x11 (by decide)).trans p.size, (e.kept .x12 (by decide)).trans p.dst, e.radix⟩
  have same : ∀ a : Word, 0x2060 ≤ a.toNat → a.toNat < 0x92000 → z.getMem a = s.getMem a := by
    intro a lo hi
    exact (e.heap.outside a (.inl (by unfold HT3.Frames.base; omega))).trans
      (p.frame a (by rintro rfl; exact absurd hi (by decide))
        (by rintro rfl; exact absurd lo (by decide)))
  have ctx : Ctx z (triples ls) := by
    refine ⟨ports, e.start, e.batch, (e.heap.outside _ (by decide)).trans (p.packet.trans index),
      fun i lo hi => static_of_fields hi (fields i lo hi), ?_⟩
    intro j lo hi
    have small := leafOf_lt lo hi
    exact leaf_keep small same (leaves _ small)
  have sv := p.saved link
  have saved : TopCall.Saved z 0x1020 :=
    ⟨(e.kept .x3 (by decide)).trans sv.ctrl, (e.heap.outside _ (by decide)).trans sv.link⟩
  have rep (S : Shape) (w : Wf S) : Rep z S (St.init S) := by
    apply Rep.init
    intro i hi
    obtain ⟨lo, hi'⟩ := wf_nodes S w i hi
    exact fields_words hi' (fields i (by omega) hi')
  have root := fields_words (by decide : 1 < 824) (fields 1 le_rfl (by decide))
  have cursor (l r : Shape) : Cursor z 1 (St.init l) (St.init r) 0 [] :=
    ⟨by rw [init_es]; rfl, by rw [init_es]; rfl, .inl ⟨root.cur, rfl, root.step⟩⟩
  have twins (l r : Shape) :
      z.getReg .x26 = twinWord ((St.init l).twins || (St.init r).twins || false) := by
    rw [init_twins, init_twins]
    exact e.saved
  exact ⟨z, _, _, setup.trans install, by omega, by omega,
    ⟨⟨e.pc, e.root, ctx, rep _ root_kids.wl, rep _ root_kids.wr, cursor _ _, twins _ _,
      .inl rfl⟩, saved⟩, e.last, fun i lo hi => output_of_fields hi (fields i lo hi)⟩

/-- Append setup to every leaf return on the same program and with the same block bound. -/
theorem leaves_seek {s : MachineState} {sk : SecretKey}
    (run : SimRun Keygen.Image2752.image s (Top.leaves sk) 29215287 (fun t ls c =>
      c.blocks = 380723 ∧ c.cycles = 87035316 ∧
      t.pc = 0x1158 ∧ t.getMem 0xb2000 = 0x1020 ∧ t.getMem 0xb2008 = 0 ∧
      ∀ i, i < 412 → Signer.HT3Marks.Triple t i ((triples ls).getD i default))) :
    SimRun Keygen.Image2752.image s (Top.leaves sk) 29276211 (fun z ls c =>
      c.blocks ≤ 380723 ∧ c.cycles ≤ 130 * c.blocks + 37602250 ∧ initialSeek ls z) := by
  refine run.then_steps_var (M := 60924) ?_
  rintro t ls c ⟨blocks, cycles, pc, link, index, marks⟩ -
  obtain ⟨z, k, cyc, steps, kc, limit, seek⟩ := keygen_initial_seek ls pc link index marks
  refine ⟨k, cyc, z, kc.trans limit, steps, le_of_eq blocks, ?_, seek⟩
  change c.cycles + cyc ≤ 130 * c.blocks + 37602250
  omega

#print axioms output_of_fields
#print axioms keygen_initial_seek
#print axioms leaves_seek

end Alias29.U2752.Top.Mem
