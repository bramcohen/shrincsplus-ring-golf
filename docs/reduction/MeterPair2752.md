# Reuse the indexed pair and arbitrary mode tip

At 3afcb8f59 in Alias29.U2752.Top.Mem keep one matched pair
execution for all modes. Specialize pair_idx to this signature.

~~~lean
variable {im : Image} {b : Word} {s : MachineState} {j : Nat} {es : List Ent}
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
        ∃ k ≤ 7 * es.length + 8, cost = ⟨43 + k, 190 + k, 1, 1⟩)
~~~

Take cc = capAt j. Since j ≥ 2 this is HT3.Frames.capacity j.
The private lists_facts_i bound with 64 times capacity implies
the required one with 32. Both input indices are smaller than
one child capacity and thus smaller than twice that capacity.
Pass the same machine, mode, memory and slot facts to pair_idx.
Under SimRun.conseq keep the PC, insertion and existential cost
witness, forgetting only x8 and the two index equations. No
change of the allowed step count is necessary.

For the first pass, specialize pair_any and tip_any to mode zero.
The destination reduces to TopCombine.loc b 159. This supplies
the unchanged two conclusions below without new run proofs.

~~~lean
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
        ∃ k ≤ 7 * es.length + 8, cost = ⟨43 + k, 190 + k, 1, 1⟩)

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
          cost = (ExecCost.mk 6 6 0 0).add ((ExecCost.mk 62 209 1 1).add ⟨k, k, 0, 0⟩))
~~~

After [MeterJoin2752](MeterJoin2752.md) the indexed pair also
serves fresh_turn1 directly. In the optional one-hit proof keep
the measured block equation and project its ExactCost to Fair
before adding the straight prefix. Thus no separate fresh turn
or intermediate pair_wide proof is required by these consumers.
Preserve the original leaf and child counts and account for the
off-route one-hit edit as a separate increment.
