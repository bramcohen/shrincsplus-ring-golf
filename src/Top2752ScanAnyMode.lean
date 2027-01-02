import Top2752ScanPair

/-!
# A tip draw and a matched pair at any mode

Status: proves the first-pass tip and join steps at any mode x7; not shown: how the scan reaches
them (`Top2752ScanTips`, `Top2752ScanLoopB` use them in recovery mode, x7 = 1).

Statements. `tip_any` is `tip_step` and `pair_any` is `pair_step` (`Top2752ScanTip`,
`Top2752ScanPair`) with x7 = `md` for any word `md` in place of x7 = 0: the run ends at
`HT3.Matched.destination b md` in place of `resume`, with the same `Inserted` facts and cost.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle merkleNodeOf packHdr0 hiMaskOf nodeHiBit)
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

private theorem lists_facts_a : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat % 8 = 0 ∧ (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel



variable {im : Image} {b : Word} {s : MachineState} {j : Nat} {es : List Ent}

theorem tip_any (c : HT3.Matched.Blocks im b) (T : List (FieldTree.Node × FieldTree.Node × FieldTree.Node))
    (hj : 412 ≤ j) (hj' : j < 824) (pc : s.pc = TopCombine.loc b 141)
    (p4 : s.getReg .x4 = addr j) (p6 : s.getReg .x6 = addr 1) {md : Word} (mode : s.getReg .x7 = md)
    (ports : TopHash.Ports s) (node : Node s j es tipLR 5) (len : es.length < 5)
    (st : Static s j) (sp : Static s (j / 2))
    (leaf : Signer.HT3Marks.Triple s (leafOf j) (T.getD (leafOf j) default))
    (tree : s.getMem 0x2008 = 0) :
    SimRun im s (tipP T j es.length) (6 + (62 + (7 * es.length + 8)))
      (fun t e cost => t.pc = HT3.Matched.destination b md ∧ Inserted s t j 5 tipLR es e ∧
        ∃ k ≤ 7 * es.length + 8,
          cost = (ExecCost.mk 6 6 0 0).add ((ExecCost.mk 62 209 1 1).add ⟨k, k, 0, 0⟩)) := by
  set n := es.length with hn
  obtain ⟨L1, L2, L3⟩ := lists_facts_a j hj'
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
    (Q := fun t a cost => t.pc = HT3.Matched.destination b md ∧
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
  have x7u : u.getReg .x7 = md :=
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
  · rw [exit.pc, x7u, HT3.Matched.target]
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

theorem pair_any (c : HT3.Matched.Blocks im b) (hj : 2 ≤ j) (hj2 : j < 412)
    (pc : s.pc = TopCombine.loc b 240)
    (p4 : s.getReg .x4 = addr j) (p6 : s.getReg .x6 = addr 1) {md : Word} (mode : s.getReg .x7 = md)
    (ports : TopHash.Ports s) (node : Node s j es (joinLR j) (capAt j))
    (len : es.length < capAt j) (st : Static s j) (sp : Static s (j / 2))
    (tree : s.getMem 0x2008 = 0) (l r : St) {li ri : Nat}
    (hli : li < HT3.Frames.capacity (2 * j)) (hri : ri < HT3.Frames.capacity (2 * j + 1))
    (p17 : s.getReg .x17 = slotAt (2 * j) li) (p18 : s.getReg .x18 = slotAt (2 * j + 1) ri)
    (hx : InMerkle (l.at' li)) (hy : InMerkle (r.at' ri))
    (lx0 : s.getMem (slotAt (2 * j) li) = nodeLo0 (l.at' li))
    (lx1 : s.getMem (slotAt (2 * j) li + 8) = nodeLo1 (l.at' li))
    (ry0 : s.getMem (slotAt (2 * j + 1) ri) = nodeLo0 (r.at' ri))
    (ry1 : s.getMem (slotAt (2 * j + 1) ri + 8) = nodeLo1 (r.at' ri)) :
    SimRun im s (askP j l r (li, ri)) (43 + (7 * es.length + 8))
      (fun t e cost => t.pc = HT3.Matched.destination b md ∧
        Inserted s t j (capAt j) (joinLR j) es e ∧
        ∃ k ≤ 7 * es.length + 8, cost = ⟨43 + k, 190 + k, 1, 1⟩) := by
  set n := es.length with hn
  obtain ⟨L1, L2, L3⟩ := lists_facts_a j (by omega)
  obtain ⟨A1, -, A3⟩ := lists_facts_a (2 * j) (by omega)
  obtain ⟨B1, -, B3⟩ := lists_facts_a (2 * j + 1) (by omega)
  have capj : HT3.Frames.capacity j = capAt j := capacity_eq hj
  rw [capj] at L3
  have j2 : 1 ≤ j / 2 ∧ j / 2 < 412 := ⟨by omega, by omega⟩
  have slotN (d : Nat) (hd : d < 32) (i : Nat) (hi : i ≤ n) :
      (slotAt j i + BitVec.ofNat 64 d).toNat = (lists j).toNat + 32 * i + d :=
    slot_nat (by omega) hd
  have slot0 : (slotAt j n).toNat = (lists j).toNat + 32 * n := by
    simpa using slotN 0 (by decide) n le_rfl
  have s0 : (slotAt j 0).toNat = (lists j).toNat := by simpa using slotN 0 (by decide) 0 (by omega)
  have lft : (slotAt (2 * j) li).toNat = (lists (2 * j)).toNat + 32 * li := by
    simpa using slot_nat (j := 2 * j) (i := li) (d := 0) (by omega) (by decide)
  have rgt : (slotAt (2 * j + 1) ri).toNat = (lists (2 * j + 1)).toNat + 32 * ri := by
    simpa using slot_nat (j := 2 * j + 1) (i := ri) (d := 0) (by omega) (by decide)
  -- fields of frame j
  have startE : TopHash.start s = slotAt j 0 := by
    rw [TopHash.start, p4, ← frameAt_zero, zext_half, ← startOf, node.start, slotAt,
      Nat.mul_zero, Nat.add_zero]
  have slotE : TopHash.slot s = slotAt j n := by
    rw [TopHash.slot, p4, ← frameAt_zero, zext_half, ← endOf, node.finish, slotAt]
  have parentE : TopHash.parent s = addr (j / 2) := by
    rw [TopHash.parent, p4, show addr j + 16 = frameAt j 16 from rfl, zext_half,
      st.parent, ofNat_toNat_word]
  have modE : TopHash.modulus s = Uniform2752.JoinLabel.divisor (modulus (j / 2)) := by
    rw [TopHash.modulus, parentE, show addr (j / 2) + 8 = frameAt (j / 2) 8 from rfl, zext_half,
      sp.modulus, Uniform2752.JoinLabel.divisor, HT3.Frames.modulus, if_pos j2.2]
    rfl
  have headerE : TopHash.header s =
      packHdr0 0 2 3 (j - 2 ^ Nat.log2 j) (8 - Nat.log2 j) 0 (hiMaskOf [l.at' li, r.at' ri]) := by
    rw [TopHash.header, p4, show addr j + 32 = frameAt j 32 from rfl, st.header,
      Packets.header_join j hj2 (by omega), hiMask_small hx hy]
  have span (p : Word) (k : Nat) (lo : 0x2060 ≤ p.toNat) (hi : p.toNat + k ≤ 2^24)
      (al : p.toNat % 8 = 0) : TopHash.Span p k :=
    ⟨lo, by rw [show MEMORY_BYTES = 16777216 from rfl]; omega, al⟩
  have ready : TopHash.PairReady s := by
    refine ⟨ports, ?_, by rw [p4]; exact span_addr (by omega), ?_, ?_⟩
    · rw [p4, p6]
      intro e
      have := congrArg BitVec.toNat e
      rw [HT3.Frames.addr_nat (by omega), HT3.Frames.addr_nat (by omega)] at this
      omega
    · rw [p17]; exact span _ _ (by omega) (by omega) (by rw [lft]; have := lists_facts_a (2 * j) (by omega); omega)
    · rw [p18]; exact span _ _ (by omega) (by omega) (by rw [rgt]; have := lists_facts_a (2 * j + 1) (by omega); omega)
  have table : HT3.Matched.Table s n (modulus (j / 2)) := by
    refine ⟨⟨by rw [p4]; exact span_addr (by omega), by rw [parentE]; exact span_addr (by omega),
      by rw [slotE]; exact span _ _ (by omega) (by omega) (by omega), ?_, ?_⟩, ?_, ?_, ?_,
      Top.Flags.fits_modulus (j / 2) j2.1 j2.2, modE⟩
    · rw [p4, slotE, slot0]; have := addr_lt (j := j) (by omega); omega
    · rw [parentE, slotE, slot0]; have := addr_lt (j := j / 2) (by omega); omega
    · rw [p4, startE, s0]; have := addr_lt (j := j) (by omega); omega
    · rw [startE, s0]; exact L2
    · rw [startE, slotE, s0, slot0]
  have run := HT3.Matched.run c pc ready table
  have query : TopHash.packet (TopHash.pairWords s) = joinQuery j (l.at' li) (r.at' ri) := by
    rw [Packets.pair_packet_nodes tree headerE (by rw [p17]; exact lx0) (by rw [p17]; exact lx1)
      (by rw [p18]; exact ry0) (by rw [p18]; exact ry1), Packets.pair_query]
  rw [query] at run
  have model : askP j l r (li, ri) = (fun a => (⟨merkleNodeOf a, li, ri⟩ : Ent)) <$>
      hQuery (joinQuery j (l.at' li) (r.at' ri)) := by
    unfold askP; rw [map_eq_bind_pure_comp]; rfl
  rw [model]
  refine (SimRun.map _ run).conseq le_rfl ?_
  rintro t e cost ⟨a, ⟨ins, k, hk, rfl⟩, rfl⟩ _
  refine ⟨by rw [ins.pc, mode], ?_, k, hk, rfl⟩
  obtain ⟨u, fresh, exit⟩ := ins.scan
  obtain ⟨pp, parsed, pslot, entry⟩ := fresh.saved
  have x4u : u.getReg .x4 = addr j := fresh.frame.trans p4
  have x16u : u.getReg .x16 = slotAt j 0 := fresh.cursor.trans startE
  have x8u : u.getReg .x8 = slotAt j n := fresh.record.trans slotE
  obtain ⟨w, out, x26w, (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl)⟩ := exit.scan
  have memp (q : Word) (h : 0x2060 ≤ q.toNat) : pp.getMem q = s.getMem q :=
    parsed.mem q (.inr h)
  have oldU : ∀ i (h : i < es.length), Slot u (slotAt j i) (modulus (j / 2)) es[i]
      (joinLR j i es[i]).1 (joinLR j i es[i]).2 (flag (es.map Ent.v) es[i].v) := by
    intro i hi
    refine slot_congr (fun d hd => ?_) (node.slots i hi)
    have a := slotN (8 * d) (by omega) i (by omega)
    rw [entry.mem _ (.inl (by rw [pslot, slotE, slot0, a]; omega)), memp _ (by rw [a]; omega)]
  have tr (x : Word) (h : x.toNat < 2^32) : (x.truncate 32).toNat = x.toNat := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt h
  have newU : Slot u (slotAt j n) (modulus (j / 2)) ⟨merkleNodeOf a, li, ri⟩
      (joinLR j n ⟨merkleNodeOf a, li, ri⟩).1 (joinLR j n ⟨merkleNodeOf a, li, ri⟩).2 0 := by
    rw [← slotE, ← pslot]
    refine ⟨entry.lo.trans (Packets.lo0_merkle a).symm, entry.hi.trans (Packets.lo1_merkle a).symm,
      ?_, ?_, ?_, ?_⟩
    · rw [half, entry.left, p17, tr _ (by rw [lft]; omega)]; rfl
    · rw [half, entry.right, p18, tr _ (by rw [rgt]; omega)]; rfl
    · rw [half, entry.label]; exact Top.Flags.label_merkle a _
    · rw [half, entry.twin]; rfl
  have x13u : u.getReg .x13 = nodeLo0 (merkleNodeOf a) :=
    fresh.low.trans (Packets.lo0_merkle a).symm
  have x15u : u.getReg .x15 = nodeLo1 (merkleNodeOf a) :=
    fresh.highWord.trans (Packets.lo1_merkle a).symm
  obtain ⟨oldW, newW, x26W, memW⟩ := scan_flags (by omega) rfl node.small
    (FieldTree.inMerkle_merkleNodeOf a) oldU newU x16u x8u x13u x15u out
  have ne4 (i : Nat) (hi : i ≤ n) (d : Nat) (hd : d < 32) :
      slotAt j i + BitVec.ofNat 64 d ≠ u.getReg .x4 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [slotN d hd i hi, x4u] at this
    have := addr_lt (j := j) (by omega)
    omega
  have toT (i : Nat) (hi : i ≤ n) {md : Nat} {e : Ent} {l r tw : Nat}
      (h : Slot w (slotAt j i) md e l r tw) : Slot t (slotAt j i) md e l r tw :=
    slot_congr (fun d hd => (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl) _ (ne4 i hi (8 * d) (by omega))) h
  have addrBig : 0x2060 ≤ (addr j).toNat := by rw [HT3.Frames.addr_nat (by omega)]; omega
  have start4 : extractWord32 (t.getMem (addr j)) 0 = extractWord32 (s.getMem (addr j)) 0 := by
    have e := exit.start
    rw [x4u, entry.mem _ (.inl (by rw [pslot, slotE, slot0]; have := addr_lt (j := j) (by omega); omega)),
      memp _ addrBig] at e
    exact e
  have startT : startOf t j = (lists j).toNat := by
    rw [startOf, half, frameAt_zero, start4, ← frameAt_zero]; exact node.start
  have finT : endOf t j = (lists j).toNat + 32 * (n + 1) := by
    have e := exit.newEnd
    rw [x4u, x8u, slot0] at e
    rw [endOf, half, frameAt_zero, e]
    ring
  have regsT : RegsPreserved tipRegs s t := by
    have sub : ∀ r ∈ HT3.Matched.changed, r ∈ tipRegs := by decide
    exact fun r hr => ins.regs r (fun h => hr (sub r h))
  have x26u : u.getReg .x26 = s.getReg .x26 :=
    (entry.kept _ (by decide)).trans (parsed.regs _ (by decide))
  refine ⟨exit.regs .x4 (by decide) |>.trans x4u, regsT, ?_, ?_, ?_, ?_⟩
  · exact node_snoc node (by omega) (FieldTree.inMerkle_merkleNodeOf a) (joinLR j)
      (fun _ _ => rfl) startT finT ⟨fun i hi => toT i (by omega) (oldW i hi), toT n le_rfl newW⟩
  · rw [x26w, x26W, x26u]
  · have n1 : (0x2008 : Word) ≠ u.getReg .x4 := by
      intro e; have := congrArg BitVec.toNat e
      rw [x4u, HT3.Frames.addr_nat (by omega)] at this; simp at this; omega
    have n2 : ∀ i ≤ n, (0x2008 : Word) ≠ slotAt j i + 24 := by
      intro i hi e
      have h2 : (0x2008 : Word).toNat = (slotAt j i + BitVec.ofNat 64 24).toNat :=
        congrArg BitVec.toNat e
      rw [slotN 24 (by decide) i hi] at h2
      simp at h2; omega
    rw [(repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl) _ n1, memW _ n2, entry.mem _ (.inl (by rw [pslot, slotE, slot0]; simp; omega)),
      parsed.tree]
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
    rw [(repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl) _ n1, memW _ n2, entry.mem _ far, parsed.mem _ buf]

#print axioms tip_any
#print axioms pair_any

end Alias29.U2752.Top.Mem
