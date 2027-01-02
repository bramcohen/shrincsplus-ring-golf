import Top2752ScanInsert
import Top2752ScanPackets
import HT3Matched2752

/-!
# A tip draw as one simulation of `tipP`

Status: proves the first-pass tip step at any represented tip with room, for any answer of the
hash; not shown: the join steps and the induction over the shape (later parts).

Statement (`tip_step`). Let frame `j` (`412 ≤ j < 824`) be a tip whose list `es` (length
`n < 5`) is represented (`Node s j es tipLR 5`), with its own and its parent's static words, the
leaf's three endpoints at `TRIPLES + 72·leafOf j`, tree word 0, the HASH ports, x4 = frame `j`,
x6 = frame 1, x7 = 0 and pc at seek. Then the machine simulates `tipP T j n` in at most
`6 + 62 + (7n + 8)` steps. For every answer `a`, with `e = ⟨merkleNodeOf a, 0, 0⟩`, the run ends
at `resume` (`loc b 159`), and `Inserted s t j 5 tipLR es e` holds:
* x4 = frame `j`, and only the registers in `tipRegs` changed;
* `Node t j (es ++ [e]) tipLR 5`;
* x26 = 1 if `e.v` was already in the list, otherwise unchanged;
* the tree word is unchanged, and so is every word outside `Writes j 5`: the HASH buffer
  `[0x2000, 0x2060)`, frame `j`'s START/END word and the slots of list `j`.
The cost is `⟨6,6,0,0⟩ + ⟨62,209,1,1⟩ + ⟨k,k,0,0⟩` with `k ≤ 7n + 8`.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle merkleNodeOf packHdr0)
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

/-- Registers a list insertion may change. -/
def tipRegs : List Reg := TopSeek.scratch ++ TopHash.clobber ++ [.x26]

/-- Words a list insertion into frame `j` with cap `c` may change. -/
def Writes (j c : Nat) (p : Word) : Prop :=
  (0x2000 ≤ p.toNat ∧ p.toNat < 0x2060) ∨ p = addr j ∨
  ((lists j).toNat ≤ p.toNat ∧ p.toNat < (lists j).toNat + 32 * c)

structure Inserted (s t : MachineState) (j c : Nat) (lr : Nat → Ent → Nat × Nat)
    (es : List Ent) (e : Ent) : Prop where
  frame : t.getReg .x4 = addr j
  regs : RegsPreserved tipRegs s t
  node : Node t j (es ++ [e]) lr c
  twins : t.getReg .x26 = if e.v ∈ es.map Ent.v then 1 else s.getReg .x26
  tree : t.getMem 0x2008 = s.getMem 0x2008
  mem : ∀ p, ¬ Writes j c p → t.getMem p = s.getMem p

/-! ### Numbers of the installed heap -/

private theorem lists_facts : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat % 8 = 0 ∧ (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem frameAt_zero (j : Nat) : frameAt j 0 = addr j := by
  simp [frameAt]

theorem zext_half (m : MachineState) (p : Word) (k : Nat) :
    (extractWord32 (m.getMem p) k).zeroExtend 64 = BitVec.ofNat 64 (half m p k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, half]

theorem ofNat_toNat_word (x : Word) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem addr_lt {j : Nat} (hj : j < 824) : (addr j).toNat + 64 ≤ 0xc0000 := by
  rw [HT3.Frames.addr_nat (by omega)]; omega

theorem span_addr {j : Nat} (hj : j < 824) : TopHash.Span (addr j) 64 := by
  have := HT3.Frames.addr_nat (j := j) (by omega)
  exact ⟨by omega, by rw [show MEMORY_BYTES = 16777216 from rfl]; omega, by omega⟩

/-! ### The tip step -/

variable {im : Image} {b : Word} {s : MachineState} {j : Nat} {es : List Ent}

theorem tip_step (c : HT3.Matched.Blocks im b) (T : List (FieldTree.Node × FieldTree.Node × FieldTree.Node))
    (hj : 412 ≤ j) (hj' : j < 824) (pc : s.pc = TopCombine.loc b 141)
    (p4 : s.getReg .x4 = addr j) (p6 : s.getReg .x6 = addr 1) (mode : s.getReg .x7 = 0)
    (ports : TopHash.Ports s) (node : Node s j es tipLR 5) (len : es.length < 5)
    (st : Static s j) (sp : Static s (j / 2))
    (leaf : Signer.HT3Marks.Triple s (leafOf j) (T.getD (leafOf j) default))
    (tree : s.getMem 0x2008 = 0) :
    SimRun im s (tipP T j es.length) (6 + (62 + (7 * es.length + 8)))
      (fun t e cost => t.pc = TopCombine.loc b 159 ∧ Inserted s t j 5 tipLR es e ∧
        ∃ k ≤ 7 * es.length + 8,
          cost = (ExecCost.mk 6 6 0 0).add ((ExecCost.mk 62 209 1 1).add ⟨k, k, 0, 0⟩)) := by
  set n := es.length with hn
  obtain ⟨L1, L2, L3⟩ := lists_facts j hj'
  have capj : HT3.Frames.capacity j = 5 := by
    rw [capacity_eq (by omega), Uniform2752.Top.cap, if_neg (by omega)]
  rw [capj] at L3
  have j2 : 1 ≤ j / 2 ∧ j / 2 < 412 := ⟨by omega, by omega⟩
  -- the seek
  obtain ⟨t1, run, pc1, x41, k1⟩ :=
    seek_tip c.scan pc hj hj' p4 p6 st node.finish len
  have mem1 (q : Word) : t1.getMem q = s.getMem q := congrFun k1.mem q
  have half1 : half t1 = half s := by funext q k; rw [half, half, mem1]
  have reg1 (r : Reg) (h : r ∉ TopSeek.scratch) : t1.getReg r = s.getReg r := k1.regs r h
  have pcH : t1.pc = TopCombine.loc b 206 := by
    rw [pc1, TopSeek.loc, TopCombine.loc, TopCombine.loc, TopCombine.off, TopCombine.off,
      BitVec.add_assoc]; rfl
  -- fields of frame j as the HASH code reads them
  have startE : TopHash.start t1 = slotAt j 0 := by
    rw [TopHash.start, x41, ← frameAt_zero, zext_half, half1, ← startOf, node.start, slotAt,
      Nat.mul_zero, Nat.add_zero]
  have slotE : TopHash.slot t1 = slotAt j n := by
    rw [TopHash.slot, x41, ← frameAt_zero, zext_half, half1, ← endOf, node.finish, slotAt]
  have parentE : TopHash.parent t1 = addr (j / 2) := by
    rw [TopHash.parent, x41, show addr j + 16 = frameAt j 16 from rfl, zext_half, half1,
      st.parent, ofNat_toNat_word]
  have modE : TopHash.modulus t1 = Uniform2752.JoinLabel.divisor (modulus (j / 2)) := by
    rw [TopHash.modulus, parentE, show addr (j / 2) + 8 = frameAt (j / 2) 8 from rfl, zext_half,
      half1, sp.modulus, Uniform2752.JoinLabel.divisor, HT3.Frames.modulus, if_pos j2.2]
    rfl
  have tripleE : TopHash.triple t1 = LeafMark.triples (leafOf j) := by
    rw [TopHash.triple, x41, show addr j + 40 = frameAt j 40 from rfl, zext_half, half1,
      st.triple hj, LeafMark.triples]
    rfl
  have headerE : TopHash.header t1 = packHdr0 0 1 3 (leafOf j) 0 0 0 := by
    rw [TopHash.header, x41, show addr j + 32 = frameAt j 32 from rfl, mem1, st.header,
      Packets.header_tip j hj' hj]
  have nonceE : TopHash.nonce t1 = BitVec.ofNat 64 n := by
    have e1 := zext_half t1 (frameAt j 0) 1
    have e0 := zext_half t1 (frameAt j 0) 0
    rw [half1, ← endOf, node.finish] at e1
    rw [half1, ← startOf, node.start] at e0
    rw [frameAt_zero] at e1 e0
    simp only [TopHash.nonce, x41, e1, e0]
    apply BitVec.eq_of_toNat_eq
    have lt : (lists j).toNat + 32 * n < 2^64 := by omega
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt (by omega : (lists j).toNat < 2^64), Nat.mod_eq_of_lt (by omega : n < 2^64)]
    have : 2^64 - (lists j).toNat + ((lists j).toNat + 32 * n) = 2^64 + 32 * n := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have leaf1 : Signer.HT3Marks.Triple t1 (leafOf j) (T.getD (leafOf j) default) := by
    unfold Signer.HT3Marks.Triple FieldTree.NodeAt at *
    simp only [mem1]
    exact leaf
  have tree1 : t1.getMem 0x2008 = 0 := (mem1 _).trans tree
  have ports1 : TopHash.Ports t1 :=
    ⟨(reg1 _ (by decide)).trans ports.mode, (reg1 _ (by decide)).trans ports.src,
      (reg1 _ (by decide)).trans ports.bytes, (reg1 _ (by decide)).trans ports.dst,
      (reg1 _ (by decide)).trans ports.radix⟩
  have lf : leafOf j < 412 := by unfold leafOf; split <;> omega
  have ready : TopHash.TipReady t1 := ⟨ports1, by rw [x41]; exact span_addr hj', by
    rw [tripleE, LeafMark.triples]
    have : 0x80000 + 72 * leafOf j < 2^64 := by omega
    refine ⟨?_, ?_, ?_⟩ <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this] <;>
      (try rw [show MEMORY_BYTES = 16777216 from rfl]) <;> omega⟩
  have slotN (d : Nat) (hd : d < 32) (i : Nat) (hi : i ≤ n) :
      (slotAt j i + BitVec.ofNat 64 d).toNat = (lists j).toNat + 32 * i + d :=
    slot_nat (by omega) hd
  have slot0 : (slotAt j n).toNat = (lists j).toNat + 32 * n := by
    simpa using slotN 0 (by decide) n le_rfl
  have space : TopHash.Space t1 := by
    refine ⟨by rw [x41]; exact span_addr hj', by rw [parentE]; exact span_addr (by omega),
      ?_, ?_, ?_⟩
    · rw [slotE]
      have := slot0
      exact ⟨by omega, by rw [show MEMORY_BYTES = 16777216 from rfl]; omega, by omega⟩
    · rw [x41, slotE, slot0]; have := addr_lt hj'; omega
    · rw [parentE, slotE, slot0]; have := addr_lt (j := j / 2) (by omega); omega
  have fit := Top.Flags.fits_modulus (j / 2) j2.1 j2.2
  have saved := ready.saved c.hash pcH space fit modE
  have query : TopHash.packet (TopHash.tipWords t1) =
      tipQuery j n (T.getD (leafOf j) default) := by
    rw [Packets.tip_packet (n := n) (by omega) leaf1 tree1 nonceE headerE tripleE,
      Packets.tip_query]
  rw [query] at saved
  -- the twin scan and the END update
  have sim := SimRun.then_steps_var (M := 7 * n + 8) saved
    (Q := fun t a cost => t.pc = TopCombine.loc b 159 ∧
      Inserted s t j 5 tipLR es ⟨merkleNodeOf a, 0, 0⟩ ∧
      ∃ k ≤ 7 * n + 8, cost = (ExecCost.mk 62 209 1 1).add ⟨k, k, 0, 0⟩) ?_
  · have both := SimRun.steps_then run sim
    have mapped := SimRun.map (fun a => (⟨merkleNodeOf a, 0, 0⟩ : Ent)) both
    have model : tipP T j n = (fun a => (⟨merkleNodeOf a, 0, 0⟩ : Ent)) <$>
        hQuery (tipQuery j n (T.getD (leafOf j) default)) := by
      unfold tipP; rw [map_eq_bind_pure_comp]; rfl
    rw [model]
    refine mapped.conseq le_rfl ?_
    rintro t e cost ⟨a, ⟨c', ⟨tpc, ins, k, hk, hc⟩, _, rfl⟩, rfl⟩ _
    exact ⟨tpc, ins, k, hk, by rw [hc]⟩
  rintro u a cost ⟨upc, ⟨pp, parsed, pslot, entry⟩, rfl⟩ _
  have x4p : pp.getReg .x4 = addr j := (parsed.regs _ (by decide)).trans x41
  have memp (q : Word) (h : 0x2060 ≤ q.toNat) : pp.getMem q = s.getMem q :=
    (parsed.mem q (.inr h)).trans (mem1 q)
  have startP : TopHash.start pp = slotAt j 0 := by
    rw [TopHash.start, x4p, parsed.mem _ (.inr (by rw [HT3.Frames.addr_nat (by omega)]; omega)), ← x41]
    exact startE
  have x4u : u.getReg .x4 = addr j := (entry.kept _ (by decide)).trans x4p
  have x16u : u.getReg .x16 = slotAt j 0 := entry.scan.trans startP
  have x8u : u.getReg .x8 = slotAt j n := entry.out.trans (pslot.trans slotE)
  have x7u : u.getReg .x7 = 0 :=
    ((entry.kept _ (by decide)).trans ((parsed.regs _ (by decide)).trans (reg1 _ (by decide)))).trans mode
  have upc' : u.pc = TopCombine.loc b 283 := by
    rw [upc, TopCombine.loc, TopCombine.loc, TopCombine.off, TopCombine.off, BitVec.add_assoc]; rfl
  have s0 : (slotAt j 0).toNat = (lists j).toNat := by simpa using slotN 0 (by decide) 0 (by omega)
  have layout : TopTwins.Layout u n := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [x16u, s0]; exact L2
    · rw [x16u, x8u, s0, slot0]
    · rw [x8u, slot0]; rw [show MEMORY_BYTES = 16777216 from rfl]; omega
    · rw [x4u, HT3.Frames.addr_nat (by omega)]; omega
    · rw [x4u, x16u, s0]; have := addr_lt hj'; omega
  obtain ⟨t, k, steps, hk, exit⟩ := layout.run c.twins upc'
  refine ⟨k, k, t, hk, steps, ?_, ?_, k, hk, rfl⟩
  · rw [exit.pc, x7u, HT3.Matched.target]; rfl
  obtain ⟨w, out, x26w, (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl)⟩ := exit.scan
  -- the old and new slots in u
  have oldU : ∀ i (h : i < es.length), Slot u (slotAt j i) (modulus (j / 2)) es[i]
      (tipLR i es[i]).1 (tipLR i es[i]).2 (flag (es.map Ent.v) es[i].v) := by
    intro i hi
    refine slot_congr (fun d hd => ?_) (node.slots i hi)
    have a := slotN (8 * d) (by omega) i (by omega)
    rw [entry.mem _ (.inl (by rw [pslot, slotE, slot0, a]; omega)), memp _ (by rw [a]; omega)]
  have newU : Slot u (slotAt j n) (modulus (j / 2)) ⟨merkleNodeOf a, 0, 0⟩ n 0 0 := by
    rw [← slotE, ← pslot]
    refine ⟨entry.lo.trans (Packets.lo0_merkle a).symm, entry.hi.trans (Packets.lo1_merkle a).symm,
      ?_, ?_, ?_, ?_⟩
    · rw [half, entry.left, nonceE, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat]
      omega
    · rw [half, entry.right]; rfl
    · rw [half, entry.label]; exact Top.Flags.label_merkle a _
    · rw [half, entry.twin]; rfl
  have x13u : u.getReg .x13 = nodeLo0 (merkleNodeOf a) :=
    ((entry.kept _ (by decide)).trans parsed.x13).trans (Packets.lo0_merkle a).symm
  have x15u : u.getReg .x15 = nodeLo1 (merkleNodeOf a) :=
    ((entry.kept _ (by decide)).trans parsed.x15).trans (Packets.lo1_merkle a).symm
  obtain ⟨oldW, newW, x26W, memW⟩ := scan_flags (by omega) rfl node.small
    (FieldTree.inMerkle_merkleNodeOf a) oldU newU x16u x8u x13u x15u out
  have ne4 (i : Nat) (hi : i ≤ n) (d : Nat) (hd : d < 32) :
      slotAt j i + BitVec.ofNat 64 d ≠ u.getReg .x4 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [slotN d hd i hi, x4u] at this
    have := addr_lt hj'
    omega
  have toT (i : Nat) (hi : i ≤ n) {md : Nat} {e : Ent} {l r tw : Nat}
      (h : Slot w (slotAt j i) md e l r tw) : Slot t (slotAt j i) md e l r tw :=
    slot_congr (fun d hd => (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl) _ (ne4 i hi (8 * d) (by omega))) h
  -- assembling
  have start4 : extractWord32 (t.getMem (addr j)) 0 = extractWord32 (s.getMem (addr j)) 0 := by
    have e := exit.start
    rw [x4u, entry.mem _ (.inl (by rw [pslot, slotE, slot0]; have := addr_lt hj'; omega)),
      memp _ (by have := addr_lt hj'; rw [HT3.Frames.addr_nat (by omega)] at *; omega)] at e
    exact e
  have startT : startOf t j = (lists j).toNat := by
    rw [startOf, half, frameAt_zero, start4, ← frameAt_zero]; exact node.start
  have finT : endOf t j = (lists j).toNat + 32 * (n + 1) := by
    have e := exit.newEnd
    rw [x4u, x8u, slot0] at e
    rw [endOf, half, frameAt_zero, e]
    ring
  have regsT : RegsPreserved tipRegs s t := by
    have a := k1.regs.trans parsed.regs (c := tipRegs) (by intro r h; simp [tipRegs, h])
      (by intro r h; simp [tipRegs, h])
    have b' := a.trans entry.kept (c := tipRegs) (fun _ h => h) (by decide)
    exact b'.trans exit.regs (c := tipRegs) (fun _ h => h) (by decide)
  have x26u : u.getReg .x26 = s.getReg .x26 :=
    (entry.kept _ (by decide)).trans ((parsed.regs _ (by decide)).trans (reg1 _ (by decide)))
  refine ⟨exit.regs .x4 (by decide) |>.trans x4u, regsT, ?_, ?_, ?_, ?_⟩
  · exact node_snoc node (by omega) (FieldTree.inMerkle_merkleNodeOf a) tipLR (fun _ _ => rfl)
      startT finT ⟨fun i hi => toT i (by omega) (oldW i hi), by
        have := toT n le_rfl newW; simpa [tipLR] using this⟩
  · rw [x26w, x26W, x26u]
  · have n1 : (0x2008 : Word) ≠ u.getReg .x4 := by
      intro e; have := congrArg BitVec.toNat e
      rw [x4u, HT3.Frames.addr_nat (by omega)] at this; simp at this; omega
    have n2 : ∀ i ≤ n, (0x2008 : Word) ≠ slotAt j i + 24 := by
      intro i hi e
      have h2 : (0x2008 : Word).toNat = (slotAt j i + BitVec.ofNat 64 24).toNat := congrArg BitVec.toNat e
      rw [slotN 24 (by decide) i hi] at h2
      simp at h2; omega
    rw [(repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl) _ n1, memW _ n2, entry.mem _ (.inl (by rw [pslot, slotE, slot0]; simp; omega)),
      parsed.tree, mem1]
  · intro q hq
    simp only [Writes, not_or, not_and, not_lt] at hq
    obtain ⟨hbuf, hne, hlist⟩ := hq
    have n1 : q ≠ u.getReg .x4 := by rw [x4u]; exact hne
    have n2 : ∀ i ≤ n, q ≠ slotAt j i + 24 := by
      intro i hi e
      have h2 : q.toNat = (slotAt j i + BitVec.ofNat 64 24).toNat := congrArg BitVec.toNat e
      rw [slotN 24 (by decide) i hi] at h2
      have := hlist (by omega)
      omega
    have far : q.toNat < (TopHash.slot pp).toNat ∨ (TopHash.slot pp).toNat + 32 ≤ q.toNat := by
      rw [pslot, slotE, slot0]
      by_cases h : (lists j).toNat ≤ q.toNat
      · have := hlist h; right; omega
      · left; omega
    have buf : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat := by
      by_cases h : 0x2000 ≤ q.toNat
      · right; exact hbuf h
      · left; omega
    rw [(repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl) _ n1, memW _ n2, entry.mem _ far, parsed.mem _ buf, mem1]

#print axioms tip_step

end Alias29.U2752.Top.Mem
