import Top2752ScanTip

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle merkleNodeOf packHdr0 hiMaskOf nodeHiBit)
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

private theorem lists_facts' : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat % 8 = 0 ∧ (lists i).toNat + 64 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem nodeHiBit_small {x : FieldTree.Node} (h : InMerkle x) : nodeHiBit x = 0 := by
  unfold InMerkle at h
  have lt : x.toNat < 2^128 := lt_of_lt_of_le h (by decide)
  unfold nodeHiBit
  rw [if_neg]
  rw [BitVec.getLsbD, Nat.testBit_eq_false_of_lt lt]
  decide

theorem hiMask_small {x y : FieldTree.Node} (hx : InMerkle x) (hy : InMerkle y) :
    hiMaskOf [x, y] = 0 := by
  rw [Packets.hiMask_two, nodeHiBit_small hx, nodeHiBit_small hy]

variable {im : Image} {b : Word} {s : MachineState} {j : Nat} {es : List Ent}

theorem pair_idx (c : HT3.Matched.Blocks im b) (hj : 2 ≤ j) (hj2 : j < 412)
    (pc : s.pc = TopCombine.loc b 240)
    (p4 : s.getReg .x4 = addr j) (p6 : s.getReg .x6 = addr 1) {md : Word} (mode : s.getReg .x7 = md)
    (ports : TopHash.Ports s) {cc : Nat} (hc : (lists j).toNat + 32 * cc ≤ 2^24)
    (node : Node s j es (joinLR j) cc) (len : es.length < cc) (st : Static s j)
    (sp : Static s (j / 2))
    (tree : s.getMem 0x2008 = 0) (l r : St) {li ri : Nat}
    (hli : li < 2 * HT3.Frames.capacity (2 * j)) (hri : ri < 2 * HT3.Frames.capacity (2 * j + 1))
    (p17 : s.getReg .x17 = slotAt (2 * j) li) (p18 : s.getReg .x18 = slotAt (2 * j + 1) ri)
    (hx : InMerkle (l.at' li)) (hy : InMerkle (r.at' ri))
    (lx0 : s.getMem (slotAt (2 * j) li) = nodeLo0 (l.at' li))
    (lx1 : s.getMem (slotAt (2 * j) li + 8) = nodeLo1 (l.at' li))
    (ry0 : s.getMem (slotAt (2 * j + 1) ri) = nodeLo0 (r.at' ri))
    (ry1 : s.getMem (slotAt (2 * j + 1) ri + 8) = nodeLo1 (r.at' ri)) :
    SimRun im s (askP j l r (li, ri)) (43 + (7 * es.length + 8))
      (fun t e cost => t.pc = HT3.Matched.destination b md ∧
        Inserted s t j cc (joinLR j) es e ∧ t.getReg .x8 = slotAt j es.length ∧
        e.li = li ∧ e.ri = ri ∧
        ∃ k ≤ 7 * es.length + 8, cost = ⟨43 + k, 190 + k, 1, 1⟩) := by
  set n := es.length with hn
  obtain ⟨L1, L2, L3⟩ := lists_facts' j (by omega)
  obtain ⟨A1, -, A3⟩ := lists_facts' (2 * j) (by omega)
  obtain ⟨B1, -, B3⟩ := lists_facts' (2 * j + 1) (by omega)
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
    · rw [p17]
      exact span _ _ (by omega) (by omega)
        (by rw [lft]; have := lists_facts' (2 * j) (by omega); omega)
    · rw [p18]
      exact span _ _ (by omega) (by omega)
        (by rw [rgt]; have := lists_facts' (2 * j + 1) (by omega); omega)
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
  refine ⟨by rw [ins.pc, mode], ?_, ins.record.trans slotE, rfl, rfl, k, hk, rfl⟩
  obtain ⟨u, fresh, exit⟩ := ins.scan
  obtain ⟨pp, parsed, pslot, entry⟩ := fresh.saved
  have x4u : u.getReg .x4 = addr j := fresh.frame.trans p4
  have x16u : u.getReg .x16 = slotAt j 0 := fresh.cursor.trans startE
  have x8u : u.getReg .x8 = slotAt j n := fresh.record.trans slotE
  obtain ⟨w, out, x26w, memw⟩ := exit.scan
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
    slot_congr (fun d hd => memw _ (ne4 i hi (8 * d) (by omega))) h
  have addrBig : 0x2060 ≤ (addr j).toNat := by rw [HT3.Frames.addr_nat (by omega)]; omega
  have start4 : extractWord32 (t.getMem (addr j)) 0 = extractWord32 (s.getMem (addr j)) 0 := by
    have e := exit.start
    rw [x4u, entry.mem _ (.inl (by
        rw [pslot, slotE, slot0]; have := addr_lt (j := j) (by omega); omega)),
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
    rw [memw _ n1, memW _ n2, entry.mem _ (.inl (by rw [pslot, slotE, slot0]; simp; omega)),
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
    rw [memw _ n1, memW _ n2, entry.mem _ far, parsed.mem _ buf]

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
  have hc : (lists j).toNat + 32 * capAt j ≤ 2^24 := by
    have := (lists_facts' j (by omega)).2.2; rw [capacity_eq hj] at this; omega
  exact (pair_idx c hj hj2 pc p4 p6 (md := md) mode ports (cc := capAt j) hc node len st sp tree l r
    (li := li) (ri := ri) (by omega) (by omega) p17 p18 hx hy lx0 lx1 ry0 ry1).conseq le_rfl
    fun _ _ _ ⟨h1, h2, _, _, _, h3⟩ _ => ⟨h1, h2, h3⟩

theorem pair_step (c : HT3.Matched.Blocks im b) (hj : 2 ≤ j) (hj2 : j < 412)
    (pc : s.pc = TopCombine.loc b 240)
    (p4 : s.getReg .x4 = addr j) (p6 : s.getReg .x6 = addr 1) (mode : s.getReg .x7 = 0)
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
      (fun t e cost => t.pc = TopCombine.loc b 159 ∧
        Inserted s t j (capAt j) (joinLR j) es e ∧
        ∃ k ≤ 7 * es.length + 8, cost = ⟨43 + k, 190 + k, 1, 1⟩) :=
  (pair_any c hj hj2 pc p4 p6 (md := 0) mode ports node len st sp tree l r
    (li := li) (ri := ri) hli hri p17 p18 hx hy lx0 lx1 ry0 ry1).conseq le_rfl
    fun _ _ _ ⟨hpc, ins, hk⟩ _ => ⟨by simpa [HT3.Matched.destination] using hpc, ins, hk⟩

end Alias29.U2752.Top.Mem
