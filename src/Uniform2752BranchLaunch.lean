import Uniform2752BranchTree
import Uniform2752KeygenHandoff

/-!
# The keygen launch, per branch, to `Handoff0`

The launch from the keygen initial state to the first seek (pc `0x137c`), on every branch of
the hash answers and with no distinctness assumption. It has three pieces:
* the loader and entry call (`TopCall.keygen_leaves`, 12 steps), then the whole leaf tree
  (`Branch.treeSeg`): one exact-cost `Seg` from the initial state;
* the first query and its record (`HT3.FirstEntry.exact_run_index`);
* the return to seek (`HT3.FirstEntry.resume`).
The step counts of the last two are existential in their HT3 statements and may depend on the
state, so each runs as its own self-run whose length is chosen from its start state
(`segIdeal`). The result is `launchAt0 : LaunchAt 29276477 380724 87096653 (Handoff0 sk) sk
(launch0 sk)`, the bounds of `KeygenPath.launchAt`, now with no `LaunchDistinct`.
-/
set_option autoImplicit false
set_option maxRecDepth 7000

namespace Alias29.U2752.Branch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.KeygenPath (Seg selfRunC Handoff0 LaunchOutside LaunchAt)
open Alias29.U2752.LeafMark (Mode)
open Alias29.U2752.HT3.FirstEntry (Stored Parent AboveRecord BelowHeap)

/-! ### Self-runs whose length is chosen from the start state -/

open Classical in
/-- The self-run from `s` of a chosen length `i ≤ M` that has a segment to `P`
whose cost meets `B`, or the empty run where there is none. -/
noncomputable def segIdeal (image : Image) (M : Nat) (B : Nat → Nat → Nat → Prop)
    (P : MachineState → Prop) (s : MachineState) : OracleComp HashSpec (MachineState × ExecCost) :=
  if h : ∃ i, i ≤ M ∧ ∃ j b, B i j b ∧ Seg image s i j b P then selfRunC image h.choose s
  else selfRunC image 0 s

theorem segIdeal_sim {image : Image} {M : Nat} {B : Nat → Nat → Nat → Prop}
    {P : MachineState → Prop} {s : MachineState}
    (h : ∃ i, i ≤ M ∧ ∃ j b, B i j b ∧ Seg image s i j b P) :
    SimRun image s (segIdeal image M B P s) M (fun t a c =>
      a = (t, c) ∧ B c.steps c.cycles c.blocks ∧ P t) := by
  unfold segIdeal
  rw [dif_pos h]
  obtain ⟨hi, j, b, hb, seg⟩ := h.choose_spec
  refine seg.sim.conseq hi ?_
  rintro t a c ⟨e, cs, cc, cb, p⟩ _
  exact ⟨e, by rw [cs, cc, cb]; exact hb, p⟩

/-! ### The three pieces -/

/-- The keygen initial state. -/
abbrev s0 (sk : SecretKey) : MachineState := initialState images2752 .keygen sk

/-- After the leaf tree: back at the caller, with the link, index, stack and frame. -/
structure Mid (sk : SecretKey) (v : MachineState) : Prop where
  pc : v.pc = LeafAll.caller .keygen + 0x10
  stack : v.getReg .x2 = BitVec.ofNat 64 (dataBase Keygen.Image2752.image)
  link : v.getMem 0xb2000 = 0x1020
  index : v.getMem 0xb2008 = 0
  frame : ∀ p, p ≠ 0xb2000 → p ≠ 0xb2008 → LeafAll.OutsideGroups .keygen 0 p →
    v.getMem p = (s0 sk).getMem p

/-- After the first query: the record and the kept ranges. -/
def Follow (v u : MachineState) : Prop :=
  ∃ a, u.pc = HT3.Launch.seek .keygen + 0x238 ∧ Stored v u a ∧ AboveRecord v u ∧ BelowHeap v u ∧
    u.getMem 0x2008 = v.getMem 0xb2008 ∧ u.getMem 0xb2008 = v.getMem 0xb2008

/-- After the return to seek. -/
def Resumed (u w : MachineState) : Prop := w.pc = HT3.Launch.seek .keygen ∧ Parent u w

/-- The entry steps and the whole leaf tree, as one segment. -/
theorem midSeg (sk : SecretKey) :
    Seg (images2752.image .keygen) (s0 sk) (12 + 29215287) (12 + 87035316) 380723 (Mid sk) := by
  obtain ⟨t0, t, entry, inv, out, saved, index, zero⟩ :=
    TopCall.keygen_leaves Signer.image Verifier.image sk
  refine Seg.steps_then entry ((treeSeg .keygen out.pc zero (out.seed inv.key)).mono ?_)
  intro v r
  obtain ⟨keep0, keep8⟩ := r.saved
  refine ⟨?_, ?_, keep0.trans saved, keep8.trans index, ?_⟩
  · rw [r.pc, out.ra]; rfl
  · exact r.stack.trans ((out.regs _ (by decide)).trans inv.sp)
  · intro p h0 h8 hp
    exact (r.frame p hp).trans ((out.frame p h0 h8).trans (congrFun inv.mem p))

theorem followSeg {v : MachineState} (pc : v.pc = LeafAll.caller .keygen + 0x10) :
    ∃ i, i ≤ 61149 ∧ ∃ j b, (j ≤ 61296 ∧ b = 1) ∧
      Seg (images2752.image .keygen) v i j b (Follow v) := by
  obtain ⟨i, j, hi, hj, run⟩ :=
    HT3.FirstEntry.exact_run_index TopCall.keygen pc TopHash.keygen HT3.Frames.keygen_firstTip
  refine ⟨i, hi, j, 1, ⟨hj, rfl⟩, ?_⟩
  refine Seg.of_sim (P := fun u a => u.pc = HT3.Launch.seek .keygen + 0x238 ∧ Stored v u a ∧
    AboveRecord v u ∧ BelowHeap v u ∧ u.getMem 0x2008 = v.getMem 0xb2008 ∧
    u.getMem 0xb2008 = v.getMem 0xb2008) (run.conseq le_rfl ?_)
  rintro u a c ⟨post, rfl⟩ _
  exact ⟨post, rfl, rfl, rfl⟩

theorem resumeSeg {v u : MachineState} (f : Follow v u) :
    ∃ i, i ≤ 29 ∧ ∃ j b, (i = j ∧ b = 0) ∧
      Seg (images2752.image .keygen) u i j b (Resumed u) := by
  obtain ⟨a, here, stored, -⟩ := f
  obtain ⟨w, k, steps, le, atSeek, done⟩ :=
    HT3.FirstEntry.resume TopTwins.keygen TopSeek.keygen (by rfl) here stored
  exact ⟨k, le, k, 0, ⟨rfl, rfl⟩, Seg.steps steps ⟨atSeek, done⟩⟩

/-! ### The handoff -/

private theorem heap_addr {p : Word}
    (hp : p.toNat < 0x2000 ∨ (0x2060 ≤ p.toNat ∧ p.toNat < 0x92040) ∨ 0x4bbb70 ≤ p.toNat) :
    p ≠ HT3.Frames.addr 512 ∧ p ≠ HT3.Frames.addr 256 + 24 := by
  constructor <;> (rintro rfl; revert hp; decide)

theorem handoff {sk : SecretKey} {v u w : MachineState} (mid : Mid sk v) (f : Follow v u)
    (r : Resumed u w) : Handoff0 sk w := by
  obtain ⟨a, _, stored, above, below, tree, index⟩ := f
  obtain ⟨pc, done⟩ := r
  refine ⟨pc, done.stack.trans (stored.stack.trans mid.stack), ?_, ?_, ?_,
    ⟨v, u, a, stored, done⟩, ?_⟩
  · exact (done.keep 0xb2000 (by decide) (by decide)).trans (stored.link.trans mid.link)
  · exact (done.keep 0xb2008 (by decide) (by decide)).trans (index.trans mid.index)
  · exact (done.keep 0x2008 (by decide) (by decide)).trans (tree.trans mid.index)
  · rintro p ⟨h0, h8, hg, hr⟩
    obtain ⟨n512, n256⟩ := heap_addr hr
    refine (done.keep p n512 n256).trans ((?_ : u.getMem p = v.getMem p).trans
      (mid.frame p h0 h8 hg))
    rcases hr with lo | mid' | hi
    · exact below p (.inl lo)
    · exact below p (.inr mid')
    · exact above p hi

/-! ### The launch -/

/-- The launch ideal: the entry and tree self-run, then the first query, then the return to
seek, each a self-run of the machine. -/
noncomputable def launch0 (sk : SecretKey) : OracleComp HashSpec MachineState :=
  Prod.fst <$> (selfRunC (images2752.image .keygen) (12 + 29215287) (s0 sk) >>= fun x =>
    segIdeal (images2752.image .keygen) 61149 (fun _ j b => j ≤ 61296 ∧ b = 1) (Follow x.1) x.1
      >>= fun y =>
    segIdeal (images2752.image .keygen) 29 (fun i j b => i = j ∧ b = 0) (Resumed y.1) y.1)

/-- **The launch, per branch.** No distinctness: every branch of `launch0` reaches a state with
`Handoff0`, within the bounds of `KeygenPath.launchAt`. -/
theorem launchAt0 (sk : SecretKey) :
    LaunchAt 29276477 380724 87096653 (Handoff0 sk) sk (launch0 sk) := by
  have inner : ∀ v, Mid sk v →
      SimRun (images2752.image .keygen) v
        (segIdeal (images2752.image .keygen) 61149 (fun _ j b => j ≤ 61296 ∧ b = 1) (Follow v) v
          >>= fun y =>
        segIdeal (images2752.image .keygen) 29 (fun i j b => i = j ∧ b = 0) (Resumed y.1) y.1)
        (61149 + 29) (fun w z c => z.1 = w ∧ c.blocks = 1 ∧ c.cycles ≤ 61296 + 29 ∧
          Handoff0 sk w) := by
    intro v mid
    refine (SimRun.bind (P₂ := fun u _ _ w z c => z = (w, c) ∧ (c.steps = c.cycles ∧
        c.blocks = 0) ∧ Resumed u w) (segIdeal_sim (followSeg mid.pc)) ?_).conseq le_rfl ?_
    · rintro u y c ⟨rfl, -, f⟩ _
      exact segIdeal_sim (resumeSeg f)
    · rintro w z c ⟨u, y, c₁, c₂, ⟨rfl, ⟨j1, b1⟩, f⟩, -, ⟨rfl, ⟨s2, b2⟩, r⟩, st2, rfl⟩ _
      refine ⟨rfl, ?_, ?_, handoff mid f r⟩ <;> simp only [ExecCost.add] <;> omega
  have run := SimRun.bind (m₂ := 61149 + 29)
    (ideal₂ := fun x : MachineState × ExecCost =>
      segIdeal (images2752.image .keygen) 61149 (fun _ j b => j ≤ 61296 ∧ b = 1) (Follow x.1) x.1
        >>= fun y =>
      segIdeal (images2752.image .keygen) 29 (fun i j b => i = j ∧ b = 0) (Resumed y.1) y.1)
    (P₂ := fun _ _ _ w (z : MachineState × ExecCost) c => z.1 = w ∧ c.blocks = 1 ∧
      c.cycles ≤ 61296 + 29 ∧ Handoff0 sk w) (midSeg sk).sim
    (by rintro v x c ⟨rfl, -, -, -, mid⟩ _; exact inner v mid)
  unfold launch0 LaunchAt
  refine ((SimRun.map Prod.fst run).conseq (by omega) ?_)
  rintro w b c ⟨z, ⟨v, x, c₁, c₂, ⟨-, -, y1, b1, -⟩, -, ⟨e, b2, y2, h⟩, -, rfl⟩, rfl⟩ _
  refine ⟨e, ?_, ?_, h⟩ <;> simp only [ExecCost.add] <;> omega

end Alias29.U2752.Branch
