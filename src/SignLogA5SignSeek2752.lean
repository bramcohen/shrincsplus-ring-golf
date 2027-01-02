import SignLogA5SignFirst2752

/-! Signer specialization of the Top2752 scan. See SignLogA5FullPass2752.md. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false
open SignerLog.HT3Clear (restricted restrict_code)
open SignerLog.HT3Walk (liveCall liveBlocks)
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

private theorem sign_init_twins : ∀ S : Shape, (St.init S).twins = false
  | .tip _ => rfl
  | .join _ l r => by
    rw [St.init, St.twins, sign_init_twins l, sign_init_twins r]
    rfl

/-- Execute the packet setup and install all 823 frames. Stop before the first tip. -/
theorem sign_initial_seek {s : MachineState} (ls : List Leaf)
    (pc : s.pc = 0x5818) (link : s.getMem 0xb2000 = 0x1010) (index : s.getMem 0xb2008 = 0)
    (leaves : ∀ i, i < 412 → Signer.HT3Marks.Triple s i ((triples ls).getD i default)) :
    ∃ z k c, Steps restricted s k c z ∧ k ≤ c ∧ c ≤ 60924 ∧ sign_retrySeek ls z := by
  obtain ⟨u, setup, p⟩ := liveCall.ports pc
  obtain ⟨z, k, c, install, kc, limit, e⟩ := HT3.Frames.run
    (restrict_code HT3.Frames.signer_at (by decide) (by decide)) p.pc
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
    rw [sign_init_twins, sign_init_twins]
    exact e.saved
  exact ⟨z, _, _, setup.trans install, by omega, by omega,
    ⟨⟨e.pc, e.root, ctx, rep _ root_kids.wl, rep _ root_kids.wr, cursor _ _, twins _ _,
      .inl rfl⟩, saved⟩, e.last, fun i lo hi => output_of_fields hi (fields i lo hi)⟩

#print axioms sign_initial_seek
end Alias29.U2752.Top.Mem
