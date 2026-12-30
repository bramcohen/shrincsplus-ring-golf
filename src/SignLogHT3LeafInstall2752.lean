import SignLogHT3HeapWalk2752
import Top2752InitialSeek

/-! See SignLogHT3LeafSeek2752, installing the heap. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open HT3.Frames (addr lists)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000

private theorem init_twins : ∀ S : Shape, (St.init S).twins = false
  | .tip _ => rfl
  | .join _ l r => by
    rw [St.init, St.twins, init_twins l, init_twins r]
    rfl

theorem install_start {s u z : MachineState} {ls : List Leaf}
    (link : s.getMem 0xb2000 = 0x1010) (index : s.getMem 0xb2008 = 0)
    (sp : s.getReg .x2 = 0x18d0)
    (leaves : ∀ i, i < 412 → Signer.HT3Marks.Triple s i ((triples ls).getD i default))
    (p : TopCall.Ports 0x5808 s u) (e : HT3.Frames.Exit 0x583c u z) :
    Start 0x5808 s (triples ls) z := by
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
  have saved : TopCall.Saved z 0x1010 :=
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
  have caller : HT3.Launch.CallerFrame s z := by
    intro a ha
    unfold HT3.Launch.CallerAddr at ha
    refine (e.heap.outside a (by unfold HT3.Frames.base; omega)).trans (p.frame a ?_ ?_)
    · rintro rfl; exact absurd ha (by decide)
    · rintro rfl; exact absurd ha (by decide)
  exact ⟨⟨e.pc,e.root,ctx,rep _ root_kids.wl,rep _ root_kids.wr,cursor _ _,twins _ _,.inl rfl⟩,
    e.last,fun i lo hi => output_of_fields (by omega) (fields i lo (by omega)),saved,
    (e.kept .x2 (by decide)).trans ((p.regs _ (by decide)).trans sp),caller⟩

#print axioms install_start
end Alias29.U2752.Top.Mem.SignerHeap
