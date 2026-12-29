import Top2752ScanLoopB
import Top2752ScanPairWide

/-!
# The lazy reads of a join in recovery mode, with wide children

Status: proves `Top2752ScanLoopB`'s loop for children whose lists reach two capacities, as a
join child's list does after its combine; not shown: the entry from the first pass's cursor and
the combine after `full`.

A join child's list holds its `done` records, at most one capacity, then the fresh records of its
combine, at most one more: the record area from `lists` to `output` holds two capacities.

Definitions.
* `HeldW T P K m es`: `Held` (`Top2752ScanLoopB`) with `cX ≤ 2·capacity (2P)` and
  `cY ≤ 2·capacity (2P + 1)`, and the complete prefixes inside one capacity:
  `|X| ≤ capacity (2P)`, `|Y| ≤ capacity (2P + 1)`.
* `LoopOutW`: `LoopOut` with `HeldW`.

Statements.
* `own_area_w`, `own_not_writes_w`: a slot word of frame `i` below two capacities is outside every
  other frame's area and writes.
* `partner_step_w`: `partner_step_b` (`Top2752ScanMoreB`) with the bounds on `cX`, `cY` replaced by
  `|X| ≤ capacity (2P)`, `|Y| ≤ capacity (2P + 1)`.
* `claim0w_all`, `claimHw_all`: `claim0_all` and `claimH_all` with `HeldW` and `LoopOutW`, same
  step bounds. Both wide claims count the exact increase in list length as compression blocks.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (loc)
set_option autoImplicit false

variable {im : Image} {b : Word}
variable {base : Word} {s : MachineState}

/-! ### Wide lists -/

private theorem big3 : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

private theorem wide : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 64 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

private theorem wide_next : ∀ i, i < 823 →
    (lists i).toNat + 64 * HT3.Frames.capacity i ≤ (lists (i + 1)).toNat := by
  decide +kernel

theorem wide_mono {i i' : Nat} (h : i < i') (h' : i' < 824) :
    (lists i).toNat + 64 * HT3.Frames.capacity i ≤ (lists i').toNat := by
  induction i', h using Nat.le_induction with
  | base => exact wide_next i (by omega)
  | succ n hn ih =>
    have a := ih (by omega)
    have b := wide_next n (by omega)
    have c := (wide n (by omega)).1
    omega

theorem own_area_w {i i' c : Nat} (hi : i < 824) (hi' : i' < 824) (ne : i ≠ i')
    (hc : c ≤ 2 * HT3.Frames.capacity i) {p : Word} (h : Own i c p) : ¬ Area i' p ∧ ¬ Buf p := by
  rcases h with h | h | ⟨n, hn, k, hk, rfl⟩
  · exact own_area hi hi' ne (Nat.zero_le _) (Or.inl h)
  · exact own_area hi hi' ne (Nat.zero_le _) (Or.inr (Or.inl h))
  obtain ⟨L1, L3⟩ := wide i hi
  obtain ⟨L1', -⟩ := wide i' hi'
  have sn := slot_nat (j := i) (i := n) (d := 8 * k) (by omega) (by omega)
  refine ⟨?_, fun b => by have := b.2; omega⟩
  rintro (e | e | ⟨a1, a2⟩)
  · have := congrArg BitVec.toNat e; rw [sn, addr_nat' hi'] at this; omega
  · have := congrArg BitVec.toNat e; rw [sn, frame_nat hi' (by decide)] at this; omega
  · rw [sn] at a1 a2
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · have := wide_mono lt hi'; omega
    · have := lists_mono gt hi; omega

theorem own_not_writes_w {i j c c' : Nat} (hi : i < 824) (hj : j < 824) (ne : i ≠ j)
    (hc : c ≤ 2 * HT3.Frames.capacity i) (hc' : c' ≤ HT3.Frames.capacity j) {p : Word}
    (h : Own i c p) : ¬ Writes j c' p := by
  obtain ⟨na, nb⟩ := own_area_w hi hj ne hc h
  rintro (b | e | ⟨a1, a2⟩)
  · exact nb b
  · exact na (Or.inl e)
  · exact na (Or.inr (Or.inr ⟨a1, by omega⟩))

theorem partner_step_w (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 24)
    {P t k : Nat}
    (hP : 1 ≤ P) (hP2 : P < 412) (h : HaveB s P t k) {X Y tX tY : List Ent}
    {lX lY : Nat → Ent → Nat × Nat} {cX cY : Nat}
    (nX : Node s (2 * P) (X ++ tX) lX cX) (nY : Node s (2 * P + 1) (Y ++ tY) lY cY)
    (fX : compOf s (2 * P) = (lists (2 * P)).toNat + 32 * X.length)
    (fY : compOf s (2 * P + 1) = (lists (2 * P + 1)).toNat + 32 * Y.length)
    (dX : X.length ≤ HT3.Frames.capacity (2 * P)) (dY : Y.length ≤ HT3.Frames.capacity (2 * P + 1))
    (ht : t < 2^20) (hk : k ≤ partners t)
    (hk' : k ≤ (if t % 2 = 0 then Y.length else X.length)) :
    ∃ u n, Steps im s n n u ∧ n ≤ 20 + 4 * (partners t - k) ∧ u.getReg .x4 = addr P ∧
      RegsPreserved TopSeek.scratch s u ∧
      (∀ p, p ≠ frameAt P 24 → u.getMem p = s.getMem p) ∧
      (((newP P X Y t).filter (fun p => decide (k ≤ partnerIdx t p)) = [] ∧ u.pc = base ∧
          stepOf u P = t + 1 ∧ curOf u P = 0) ∨
        ∃ p q', (newP P X Y t).filter (fun p => decide (k ≤ partnerIdx t p)) = p :: q' ∧
          p.1 < X.length ∧ p.2 < Y.length ∧ partnerIdx t p < partners t ∧
          partnerIdx t p < (if t % 2 = 0 then Y.length else X.length) ∧
          u.pc = loc base 99 ∧ stepOf u P = stepOf s P ∧
          curOf u P = (slotAt (partnerFrame P t) (partnerIdx t p + 1)).toNat ∧
          u.getReg .x17 = slotAt (2 * P) p.1 ∧ u.getReg .x18 = slotAt (2 * P + 1) p.2 ∧
          q' = (newP P X Y t).filter
            (fun p' => decide (partnerIdx t p + 1 ≤ partnerIdx t p'))) := by
  have bX : X.length ≤ cX := by have := nX.bound; simp only [List.length_append] at this; omega
  have bY : Y.length ≤ cY := by have := nY.bound; simp only [List.length_append] at this; omega
  have hP2' : (2 * P) / 2 = P := by omega
  have hP1' : (2 * P + 1) / 2 = P := by omega
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · have eD : 2 * P + t % 2 = 2 * P := by omega
    have eO : partnerFrame P t = 2 * P + 1 := by rw [partnerFrame, if_pos e]
    have c1 : ¬ (t % 2 = 1) := by omega
    have pt : partners t = t / 2 := by unfold partners; omega
    rw [if_pos e] at hk'
    obtain ⟨u, n, run, hn, u4, regs, mem, res⟩ := scan_run_b (nD := X.length) (nO := Y.length)
      c pc hP hP2 h (by rw [eD]; exact nX.start) (by rw [eO]; exact nY.start)
      (by rw [eD]; exact fX) (by rw [eO]; exact fY) (by rw [eD]; omega) (by rw [eO]; omega)
      ht hk hk'
    simp only [eD, eO, c1, if_false] at res
    have kB : k ≤ bound t k X.length Y.length := by unfold bound; split <;> omega
    have bP : bound t k X.length Y.length ≤ partners t ∨ bound t k X.length Y.length = k := by
      unfold bound; split <;> omega
    have live (m : Nat) (a : k ≤ m) (b : m < bound t k X.length Y.length) :
        t / 2 < X.length ∧ m < Y.length ∧ m < partners t := by
      unfold bound at b; split at b <;> omega
    have lab (m : Nat) (a : k ≤ m) (b : m < bound t k X.length Y.length) :
        half s (slotAt (2 * P + 1) m + 24) 0 = half s (slotAt (2 * P) (t / 2) + 24) 0 ↔
          agree P (X.getD (t / 2) default).v (Y.getD m default).v = true := by
      obtain ⟨hX, hmY, -⟩ := live m a b
      rw [(nY.slots m (by simp only [List.length_append]; omega)).label,
        (nX.slots (t / 2) (by simp only [List.length_append]; omega)).label,
        List.getElem_append_left hmY, List.getElem_append_left hX, hP2', hP1', agree,
        List.getD_eq_getElem _ _ hmY, List.getD_eq_getElem _ _ hX, beq_iff_eq]
      exact eq_comm
    have q0 := queue_even_b (j := P) (c := k) (X := X) (Y := Y) e
    refine ⟨u, n, run, by clear res; omega, u4, regs, mem, ?_⟩
    rcases res with ⟨upc, no, st, cu⟩ | ⟨i, h1, h2, hit, no, upc, st, cu, u17, u18⟩
    · refine Or.inl ⟨?_, upc, st, cu⟩
      rw [q0, scanList_skip (i := bound t k X.length Y.length) kB (fun m a b =>
        Bool.eq_false_iff.mpr (fun hgm => no m a b ((lab m a b).2 hgm))), scanList_ge le_rfl,
        List.map_nil]
    · obtain ⟨hX, hiY, hiP⟩ := live i h1 h2
      have gi := (lab i h1 h2).1 hit
      have sk := scanList_skip (B := bound t k X.length Y.length) h1 (fun m a b =>
        Bool.eq_false_iff.mpr (fun hgm => no m a b ((lab m a (by omega)).2 hgm)))
      rw [scanList_step h2, if_pos gi] at sk
      have bEq : bound t (i + 1) X.length Y.length = bound t k X.length Y.length := by
        unfold bound; rw [if_pos hX, if_pos hX]
      refine Or.inr ⟨(t / 2, i), _, by rw [q0, sk, List.map_cons], hX, hiY,
        by simp [partnerIdx, e]; omega, by simp [partnerIdx, e]; omega, upc, st, ?_, u17, u18, ?_⟩
      · rw [cu, eO]; simp [partnerIdx, e]
      · have : partnerIdx t (t / 2, i) = i := by simp [partnerIdx, e]
        rw [this, queue_even_b e, bEq]
  · have eD : 2 * P + t % 2 = 2 * P + 1 := by omega
    have eO : partnerFrame P t = 2 * P := by rw [partnerFrame, if_neg (by omega)]
    have c0 : ¬ (t % 2 = 0) := by omega
    have pt : partners t = t / 2 + 1 := by unfold partners; omega
    rw [if_neg c0] at hk'
    obtain ⟨u, n, run, hn, u4, regs, mem, res⟩ := scan_run_b (nD := Y.length) (nO := X.length)
      c pc hP hP2 h (by rw [eD]; exact nY.start) (by rw [eO]; exact nX.start)
      (by rw [eD]; exact fY) (by rw [eO]; exact fX) (by rw [eD]; omega) (by rw [eO]; omega)
      ht hk hk'
    simp only [eO, e, if_true] at res
    have kB : k ≤ bound t k Y.length X.length := by unfold bound; split <;> omega
    have bP : bound t k Y.length X.length ≤ partners t ∨ bound t k Y.length X.length = k := by
      unfold bound; split <;> omega
    have live (m : Nat) (a : k ≤ m) (b : m < bound t k Y.length X.length) :
        t / 2 < Y.length ∧ m < X.length ∧ m < partners t := by
      unfold bound at b; split at b <;> omega
    have lab (m : Nat) (a : k ≤ m) (b : m < bound t k Y.length X.length) :
        half s (slotAt (2 * P) m + 24) 0 = half s (slotAt (2 * P + 1) (t / 2) + 24) 0 ↔
          agree P (X.getD m default).v (Y.getD (t / 2) default).v = true := by
      obtain ⟨hY, hmX, -⟩ := live m a b
      rw [(nX.slots m (by simp only [List.length_append]; omega)).label,
        (nY.slots (t / 2) (by simp only [List.length_append]; omega)).label,
        List.getElem_append_left hmX, List.getElem_append_left hY, hP2', hP1', agree,
        List.getD_eq_getElem _ _ hmX, List.getD_eq_getElem _ _ hY, beq_iff_eq]
    have q0 := queue_odd_b (j := P) (c := k) (X := X) (Y := Y) e
    refine ⟨u, n, run, by clear res; omega, u4, regs, mem, ?_⟩
    rcases res with ⟨upc, no, st, cu⟩ | ⟨i, h1, h2, hit, no, upc, st, cu, u17, u18⟩
    · refine Or.inl ⟨?_, upc, st, cu⟩
      rw [q0, scanList_skip (i := bound t k Y.length X.length) kB (fun m a b =>
        Bool.eq_false_iff.mpr (fun hgm => no m a b ((lab m a b).2 hgm))), scanList_ge le_rfl,
        List.map_nil]
    · obtain ⟨hY, hiX, hiP⟩ := live i h1 h2
      have gi := (lab i h1 h2).1 hit
      have sk := scanList_skip (B := bound t k Y.length X.length) h1 (fun m a b =>
        Bool.eq_false_iff.mpr (fun hgm => no m a b ((lab m a (by omega)).2 hgm)))
      rw [scanList_step h2, if_pos gi] at sk
      have bEq : bound t (i + 1) Y.length X.length = bound t k Y.length X.length := by
        unfold bound; rw [if_pos hY, if_pos hY]
      refine Or.inr ⟨(i, t / 2), _, by rw [q0, sk, List.map_cons], hiX, hY,
        by simp [partnerIdx, e]; omega, by simp [partnerIdx, e]; omega, upc, st, ?_, u17, u18, ?_⟩
      · rw [cu, eO]; simp [partnerIdx, e]
      · have : partnerIdx t (i, t / 2) = i := by simp [partnerIdx, e]
        rw [this, queue_odd_b e, bEq]

structure HeldW (T : Leaves) (P : Nat) (K : Ch) (m : MachineState) (es : List Ent) : Prop where
  env : Env m T P
  node : Node m P es (joinLR P) (capAt P)
  nX : Node m (2 * P) (K.X ++ K.tX) K.lX K.cX
  nY : Node m (2 * P + 1) (K.Y ++ K.tY) K.lY K.cY
  fX : compOf m (2 * P) = (lists (2 * P)).toNat + 32 * K.X.length
  fY : compOf m (2 * P + 1) = (lists (2 * P + 1)).toNat + 32 * K.Y.length
  capX : K.cX ≤ 2 * HT3.Frames.capacity (2 * P)
  capY : K.cY ≤ 2 * HT3.Frames.capacity (2 * P + 1)
  dX : K.X.length ≤ HT3.Frames.capacity (2 * P)
  dY : K.Y.length ≤ HT3.Frames.capacity (2 * P + 1)

structure LoopOutW (b : Word) (T : Leaves) (P : Nat) (K : Ch) (s t : MachineState)
    (es : List Ent) : Prop where
  pc : t.pc = TopCombine.loc b 300
  frame : t.getReg .x4 = addr P
  mode : t.getReg .x7 = 1
  held : HeldW T P K t es
  regs : RegsPreserved visitRegs s t
  mem : ∀ p, ¬ Writes P (capAt P) p → p ≠ frameAt P 24 → t.getMem p = s.getMem p

theorem LoopOutW.pre {T : Leaves} {P : Nat} {K : Ch} {s w t : MachineState} {es : List Ent}
    (h : LoopOutW b T P K w t es) (regs : RegsPreserved visitRegs s w)
    (mem : ∀ p, ¬ Writes P (capAt P) p → p ≠ frameAt P 24 → w.getMem p = s.getMem p) :
    LoopOutW b T P K s t es :=
  ⟨h.pc, h.frame, h.mode, h.held, fun r hr => (h.regs r hr).trans (regs r hr),
    fun p a e => (h.mem p a e).trans (mem p a e)⟩

theorem HeldW.keep24 {T : Leaves} {P : Nat} {K : Ch} {m m' : MachineState} {es : List Ent}
    (hP : 2 ≤ P) (hP2 : P < 412) (h : HeldW T P K m es)
    (regs : ∀ r ∈ portRegs, m'.getReg r = m.getReg r)
    (same : ∀ p, p ≠ frameAt P 24 → m'.getMem p = m.getMem p) : HeldW T P K m' es := by
  have P8 : P < 824 := by omega
  have f24 := frame_nat P8 (show 24 < 64 by decide)
  have t0 : (0x2008 : Word) ≠ frameAt P 24 := fun e => by
    have := congrArg BitVec.toNat e
    rw [f24, show (0x2008 : Word).toNat = 0x2008 from rfl] at this
    omega
  have kid (i c : Nat) (hi : i < 824) (ne : i ≠ P) (hc : c ≤ 2 * HT3.Frames.capacity i) (p : Word)
      (hp : Own i c p) : p ≠ frameAt P 24 := fun e =>
    (own_area_w hi P8 ne hc hp).1 (Or.inr (Or.inl e))
  refine ⟨h.env.keep le_rfl regs (fun p lo hi => same p (fun e => by rw [e, f24] at hi; omega))
      (fun i _ _ hi off ho => same _ (frame_ne hi P8 (by simp at ho; omega) (by decide)
        (Or.inr (by simp at ho; omega))))
      ((same _ t0).trans h.env.tree),
    node_keep24 P8 (capAt_le hP) same h.node,
    node_congr (fun p hp => same p (kid _ _ (by omega) (by omega) h.capX p hp)) h.nX,
    node_congr (fun p hp => same p (kid _ _ (by omega) (by omega) h.capY p hp)) h.nY,
    ?_, ?_, h.capX, h.capY, h.dX, h.dY⟩
  · show half m' (frameAt (2 * P) 40) 1 = _
    rw [half, same _ (frame_ne (by omega) P8 (by decide) (by decide) (Or.inl (by omega)))]
    exact h.fX
  · show half m' (frameAt (2 * P + 1) 40) 1 = _
    rw [half, same _ (frame_ne (by omega) P8 (by decide) (by decide) (Or.inl (by omega)))]
    exact h.fY

theorem HeldW.ins {T : Leaves} {P : Nat} {K : Ch} {m m' : MachineState} {es : List Ent} {e : Ent}
    (hP : 2 ≤ P) (hP2 : P < 412) (h : HeldW T P K m es)
    (ins : Inserted m m' P (capAt P) (joinLR P) es e) : HeldW T P K m' (es ++ [e]) := by
  have P8 : P < 824 := by omega
  have regs : RegsPreserved visitRegs m m' :=
    fun r hr => ins.regs r (fun h => hr (List.mem_append_left _ h))
  refine ⟨h.env.keep le_rfl (RegsPreserved.ports regs ports_visit)
      (fun p lo hi => ins.mem p (writes_low P8 lo hi))
      (fun i _ _ hi off ho => ins.mem _ (writes_static P8 hi ho)) (ins.tree.trans h.env.tree),
    ins.node,
    node_congr (fun p hp => ins.mem p
      (own_not_writes_w (by omega) P8 (by omega) h.capX (capAt_le hP) hp)) h.nX,
    node_congr (fun p hp => ins.mem p
      (own_not_writes_w (by omega) P8 (by omega) h.capY (capAt_le hP) hp)) h.nY,
    ?_, ?_, h.capX, h.capY, h.dX, h.dY⟩
  · show half m' (frameAt (2 * P) 40) 1 = _
    rw [half, ins.mem _ (writes_static P8 (show 2 * P < 824 by omega) (by simp))]
    exact h.fX
  · show half m' (frameAt (2 * P + 1) 40) 1 = _
    rw [half, ins.mem _ (writes_static P8 (show 2 * P + 1 < 824 by omega) (by simp))]
    exact h.fY

/-! ### The loop -/

def Claim0W (im : Image) (b : Word) (T : Leaves) (P : Nat) (K : Ch) (f : Nat) : Prop :=
  ∀ (s : MachineState) (es : List Ent) (sm : Nat),
    s.pc = TopCombine.loc b 141 → s.getReg .x4 = addr P → s.getReg .x7 = 1 → HeldW T P K s es →
    curOf s P = 0 → stepOf s P = sm → mu P K es sm ≤ f →
    SimRun im s (runB P K f es sm []) ((2 * f + 1) * unitB P K)
      (fun t es' c => LoopOutW b T P K s t es' ∧ Fair c ∧ es.length + c.blocks = es'.length)

def ClaimHW (im : Image) (b : Word) (T : Leaves) (P : Nat) (K : Ch) (f : Nat) : Prop :=
  ∀ (s : MachineState) (es : List Ent) (t j : Nat),
    s.pc = loc (TopCombine.loc b 141) 24 → HaveB s P t j → HeldW T P K s es → stepOf s P = t →
    j ≤ partners t → j ≤ (if t % 2 = 0 then K.Y.length else K.X.length) →
    t < K.X.length + K.Y.length → es.length < capAt P → mu P K es (t + 1) ≤ f →
    SimRun im s (runB P K f es (t + 1)
        ((newP P K.X K.Y t).filter fun p => decide (j ≤ partnerIdx t p)))
      ((2 * f + 2) * unitB P K)
      (fun u es' c => LoopOutW b T P K s u es' ∧ Fair c ∧ es.length + c.blocks = es'.length)

/-- `seek` at a full frame goes to `full`. -/
theorem full_exit_w (c : HT3.Matched.Blocks im b) {T : Leaves} {P : Nat} {K : Ch} (hP : 2 ≤ P)
    (hP2 : P < 412) {s : MachineState} {es : List Ent} (pc : s.pc = TopCombine.loc b 141)
    (p4 : s.getReg .x4 = addr P) (p7 : s.getReg .x7 = 1) (h : HeldW T P K s es)
    (full : capAt P ≤ es.length) :
    SimRun im s (pure es : OracleComp HashSpec (List Ent)) 4
      (fun t es' c => LoopOutW b T P K s t es' ∧ Fair c ∧ es.length + c.blocks = es'.length) := by
  obtain ⟨L1, L2⟩ := big3 P (by omega)
  have hb := h.node.bound
  have cP := capAt_le hP
  obtain ⟨t, run, tpc, t4, k⟩ := seek_full c.scan pc hP (by omega) p4 h.env.root
    (h.env.statics P (by omega) le_rfl (by omega)) h.node.finish (by omega) full
  have m0 := getMem_of_mem k.mem
  refine (SimRun.of_steps_val es run).conseq le_rfl ?_
  rintro u es' cost ⟨rfl, rfl, rfl⟩ -
  exact ⟨⟨tpc.trans (full_pc b), t4, (k.regs .x7 (by decide)).trans p7,
    h.keep24 hP hP2 (RegsPreserved.ports (kept_visit k) ports_visit) (fun p _ => m0 p),
    kept_visit k, fun p _ _ => m0 p⟩, fair_steps run, rfl⟩

theorem claim0w_of (c : HT3.Matched.Blocks im b) (T : Leaves) {P : Nat} (K : Ch) (hP : 2 ≤ P)
    (hP2 : P < 412) {f : Nat} (ih : ∀ f', f = f' + 1 → ClaimHW im b T P K f') :
    Claim0W im b T P K f := by
  intro s es sm pc p4 p7 h c0 st hm
  have U1 : unitB P K = 100 + 4 * (K.cX + K.cY) + 7 * capAt P := rfl
  have e0 : unitB P K ≤ (2 * f + 1) * unitB P K := Nat.le_mul_of_pos_left _ (by omega)
  by_cases full : capAt P ≤ es.length
  · rw [runB, moreB_full f full]
    exact (full_exit_w c hP hP2 pc p4 p7 h full).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨u1, run1, pc1, u14, k1⟩ := seek_join c.scan pc hP hP2 p4 h.env.root
    (h.env.statics P (by omega) le_rfl (by omega)) h.node.finish
    (by unfold capAt at full; omega)
  have m1 := getMem_of_mem k1.mem
  have h1 := h.keep24 hP hP2 (RegsPreserved.ports (kept_visit k1) ports_visit) (fun p _ => m1 p)
  obtain ⟨st1, cu1⟩ := step_cur_eq (P := P) (m1 (frameAt P 24))
  have bX := h1.nX.bound
  have bY := h1.nY.bound
  simp only [List.length_append] at bX bY
  have hcX := h1.capX
  have hcY := h1.capY
  have dX := h1.dX
  have dY := h1.dY
  have u17 : u1.getReg .x7 = 1 := (k1.regs .x7 (by decide)).trans p7
  obtain ⟨u2, n2, run2, hn2, k2, u24, hfull, hhave⟩ := draw_have_b c.scan pc1 (by omega) hP2 u14
    u17 (h1.env.statics P (by omega) le_rfl (by omega)) (cu1.trans c0) h1.nX.start h1.nY.start
    h1.fX h1.fY (by omega) (by omega)
  have m2 := getMem_of_mem k2.mem
  have h2 := h1.keep24 hP hP2 (RegsPreserved.ports (kept_visit k2) ports_visit) (fun p _ => m2 p)
  obtain ⟨st2, -⟩ := step_cur_eq (P := P) (m2 (frameAt P 24))
  have run := run1.trans run2
  have regs12 : RegsPreserved visitRegs s u2 :=
    fun r hr => ((kept_visit k2) r hr).trans ((kept_visit k1) r hr)
  have mem12 (p : Word) : u2.getMem p = s.getMem p := (m2 p).trans (m1 p)
  have s2 : stepOf u2 P = sm := by rw [st2, st1, st]
  have u27 : u2.getReg .x7 = 1 := (k2.regs .x7 (by decide)).trans u17
  by_cases dn : K.X.length + K.Y.length ≤ sm
  · have u2pc := hfull (by rw [st1, st]; exact dn)
    rw [runB, moreB_done f dn]
    refine (SimRun.of_steps_val es run).conseq (by omega) ?_
    rintro u es' cost ⟨rfl, rfl, rfl⟩ -
    exact ⟨⟨u2pc.trans (full_pc b), u24, u27, h2, regs12, fun p _ _ => mem12 p⟩, fair_steps run, rfl⟩
  obtain ⟨u2pc, hv⟩ := hhave (by rw [st1, st]; omega)
  rw [st1, st] at hv
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by unfold mu at hm; omega⟩
  have rest := ih f' rfl u2 es sm 0 u2pc hv h2 s2 (Nat.zero_le _) (Nat.zero_le _) (by omega)
    (by omega) (by unfold mu at hm ⊢; omega)
  rw [filter_zero] at rest
  rw [runB, moreB_draw f' full (by omega)]
  have e : (2 * (f' + 1) + 1) * unitB P K = (2 * f' + 2) * unitB P K + unitB P K := by ring
  refine (SimRun.steps_then run rest).conseq (by omega) ?_
  rintro u es' cost ⟨c', ⟨o, fc, counted⟩, -, ec⟩ -
  exact ⟨o.pre regs12 (fun p _ _ => mem12 p), by rw [ec]; exact (fair_steps run).add fc,
    by simpa only [ec, ExecCost.add, Nat.zero_add] using counted⟩

theorem claimHw_of (c : HT3.Matched.Blocks im b) (T : Leaves) {P : Nat} (K : Ch) (hP : 2 ≤ P)
    (hP2 : P < 412) {f : Nat} (ih : ∀ f', f = f' + 1 → ClaimHW im b T P K f') :
    ClaimHW im b T P K f := by
  intro s es t j pc hv h st hj hj' ht hlen hm
  have h0 := claim0w_of c T K hP hP2 ih
  obtain ⟨A1, A2⟩ := big3 (2 * P) (by omega)
  obtain ⟨B1, B2⟩ := big3 (2 * P + 1) (by omega)
  have bX := h.nX.bound
  have bY := h.nY.bound
  simp only [List.length_append] at bX bY
  have hcX := h.capX
  have hcY := h.capY
  have dX := h.dX
  have dY := h.dY
  have pt : partners t ≤ K.cX + K.cY := by unfold partners; omega
  have U1 : unitB P K = 100 + 4 * (K.cX + K.cY) + 7 * capAt P := rfl
  obtain ⟨w, n, run, hn, w4, regs, mem, res⟩ := partner_step_w c.scan pc (by omega) hP2 hv
    h.nX h.nY h.fX h.fY h.dX h.dY (by omega) hj hj'
  have hW := h.keep24 hP hP2 (RegsPreserved.ports (scratch_visit regs) ports_visit) mem
  have w7 : w.getReg .x7 = 1 := (regs .x7 (by decide)).trans hv.mode
  have memW (p : Word) (_ : ¬ Writes P (capAt P) p) (hp : p ≠ frameAt P 24) :
      w.getMem p = s.getMem p := mem p hp
  rcases res with ⟨qe, wpc, stw, cuw⟩ |
      ⟨⟨li, ri⟩, q', qe, p1, p2, pi, pi', wpc, stw, cuw, w17, w18, q'e⟩
  · rw [qe]
    have rest := h0 w es (t + 1) wpc w4 w7 hW cuw stw hm
    have e : (2 * f + 2) * unitB P K = (2 * f + 1) * unitB P K + unitB P K := by ring
    refine (SimRun.steps_then run rest).conseq (by omega) ?_
    rintro u es' cost ⟨c', ⟨o, fc, counted⟩, -, ec⟩ -
    exact ⟨o.pre (scratch_visit regs) memW, by rw [ec]; exact (fair_steps run).add fc,
      by simpa only [ec, ExecCost.add, Nat.zero_add] using counted⟩
  have hf : ¬ capAt P ≤ es.length := by omega
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by unfold mu at hm; omega⟩
  rw [qe, runB, moreB_ask f' hf, askB_eq]
  simp only at p1 p2 pi pi' w17 w18 cuw
  have l1 : li < (K.X ++ K.tX).length := by simp only [List.length_append]; omega
  have l2 : ri < (K.Y ++ K.tY).length := by simp only [List.length_append]; omega
  have eX : (St.tip (K.X ++ K.tX)).at' li = (K.X ++ K.tX)[li].v := by
    show ((K.X ++ K.tX).getD li default).v = _
    rw [List.getD_eq_getElem _ _ l1]
  have eY : (St.tip (K.Y ++ K.tY)).at' ri = (K.Y ++ K.tY)[ri].v := by
    show ((K.Y ++ K.tY).getD ri default).v = _
    rw [List.getD_eq_getElem _ _ l2]
  have pr := pair_any c hP hP2 (by rw [loc99]; exact wpc) w4 hW.env.root w7 hW.env.ports hW.node
    hlen (hW.env.statics P (by omega) le_rfl (by omega))
    (hW.env.statics (P / 2) (by omega) (by omega) (by omega)) hW.env.tree
    (.tip (K.X ++ K.tX)) (.tip (K.Y ++ K.tY)) (by omega) (by omega) w17 w18
    (by rw [eX]; exact hW.nX.small _ (List.getElem_mem l1))
    (by rw [eY]; exact hW.nY.small _ (List.getElem_mem l2))
    (by rw [eX]; exact (hW.nX.slots li l1).lo) (by rw [eX]; exact (hW.nX.slots li l1).hi)
    (by rw [eY]; exact (hW.nY.slots ri l2).lo) (by rw [eY]; exact (hW.nY.slots ri l2).hi)
  have e : (2 * (f' + 1) + 2) * unitB P K = (2 * f' + 2) * unitB P K + 2 * unitB P K := by ring
  refine (SimRun.steps_then run (SimRun.bind pr
      (P₂ := fun _ _ _ u es' c => LoopOutW b T P K w u es' ∧ Fair c ∧
        es.length + 1 + c.blocks = es'.length)
      (m₂ := 15 + (2 * f' + 2) * unitB P K) ?_)).conseq (by omega) ?_
  · rintro w' e c₁ ⟨wpc', ins, -⟩ -
    have h' := hW.ins hP hP2 ins
    have w'7 : w'.getReg .x7 = 1 := (ins.regs .x7 (by decide)).trans w7
    obtain ⟨st', cu'⟩ := step_cur_eq (P := P) (ins.mem _ (writes24 (show P < 824 by omega)))
    have memI (p : Word) (a : ¬ Writes P (capAt P) p) (_ : p ≠ frameAt P 24) :
        w'.getMem p = w.getMem p := ins.mem p a
    have regsI : RegsPreserved visitRegs w w' :=
      fun r hr => ins.regs r (fun h => hr (List.mem_append_left _ h))
    have pc' : w'.pc = TopCombine.loc b 141 := wpc'.trans (dest1 b)
    by_cases full' : capAt P ≤ (es ++ [e]).length
    · rw [moreB_full f' full']
      refine (full_exit_w c hP hP2 pc' ins.frame w'7 h' full').conseq (by omega) ?_
      rintro u es' cost ⟨o, fc, counted⟩ -
      exact ⟨o.pre regsI memI, fc, by simpa only [List.length_append, List.length_singleton] using counted⟩
    obtain ⟨u1, run1, pc1, u14, k1⟩ := seek_join c.scan pc' hP hP2 ins.frame h'.env.root
      (h'.env.statics P (by omega) le_rfl (by omega)) h'.node.finish
      (by unfold capAt at full'; omega)
    have m1 := getMem_of_mem k1.mem
    have h1 := h'.keep24 hP hP2 (RegsPreserved.ports (kept_visit k1) ports_visit)
      (fun p _ => m1 p)
    obtain ⟨st1, cu1⟩ := step_cur_eq (P := P) (m1 (frameAt P 24))
    have s1 : stepOf u1 P = t := st1.trans (st'.trans (stw.trans st))
    have bF := big3 (partnerFrame P t) (by unfold partnerFrame; split <;> omega)
    have curE : curOf u1 P = (lists (partnerFrame P (stepOf u1 P))).toNat +
        32 * (partnerIdx t (li, ri) + 1) := by
      rw [s1, cu1, cu', cuw, slot_toNat (by omega)]
    obtain ⟨u2, run2, pc2, k2, hv2⟩ := live_have_b c.scan pc1 (by omega) hP2 u14
      ((k1.regs .x7 (by decide)).trans w'7) (h1.env.statics P (by omega) le_rfl (by omega)) curE
    have m2 := getMem_of_mem k2.mem
    have h2 := h1.keep24 hP hP2 (RegsPreserved.ports (kept_visit k2) ports_visit)
      (fun p _ => m2 p)
    have s2 : stepOf u2 P = t := ((step_cur_eq (P := P) (m2 (frameAt P 24))).1).trans s1
    rw [s1] at hv2
    have rest := ih f' rfl u2 (es ++ [e]) t (partnerIdx t (li, ri) + 1) pc2 hv2 h2 s2
      (by omega) (by omega) ht (by omega)
      (by unfold mu at hm ⊢; simp only [List.length_append, List.length_singleton]; omega)
    rw [← q'e] at rest
    have run12 := run1.trans run2
    refine (SimRun.steps_then run12 rest).conseq (by omega) ?_
    rintro u es' cost ⟨c', ⟨o, fc, counted⟩, -, e2⟩ -
    refine ⟨(o.pre (fun r hr => ((kept_visit k2) r hr).trans ((kept_visit k1) r hr))
      (fun p _ _ => (m2 p).trans (m1 p))).pre regsI memI, ?_, ?_⟩
    · rw [e2]; exact (fair_steps run12).add fc
    · simpa only [e2, ExecCost.add, Nat.zero_add, List.length_append, List.length_singleton]
        using counted
  · rintro u es' cost ⟨c', ⟨w', e, c₁, c₂, ⟨-, -, kk, hk, ce⟩, -, ⟨o, f2, counted⟩, -, e2⟩, -, e3⟩ -
    rw [e3, e2, ce]
    refine ⟨o.pre (scratch_visit regs) memW, ?_, ?_⟩
    · exact (fair_steps run).add (Fair.add (fair_cost (by omega) (by omega)) f2)
    · simp only [ExecCost.add, Nat.zero_add]
      omega

theorem claimHw_all (c : HT3.Matched.Blocks im b) (T : Leaves) {P : Nat} (K : Ch) (hP : 2 ≤ P)
    (hP2 : P < 412) : ∀ f, ClaimHW im b T P K f
  | 0 => claimHw_of c T K hP hP2 (fun f' h => absurd h (by omega))
  | f + 1 => claimHw_of c T K hP hP2 (fun f' h => by
      obtain rfl : f = f' := by omega
      exact claimHw_all c T K hP hP2 f)

theorem claim0w_all (c : HT3.Matched.Blocks im b) (T : Leaves) {P : Nat} (K : Ch) (hP : 2 ≤ P)
    (hP2 : P < 412) (f : Nat) : Claim0W im b T P K f :=
  claim0w_of c T K hP hP2 (fun f' _ => claimHw_all c T K hP hP2 f')

#print axioms own_area_w
#print axioms own_not_writes_w
#print axioms partner_step_w
#print axioms HeldW.keep24
#print axioms HeldW.ins
#print axioms full_exit_w
#print axioms claimHw_all
#print axioms claim0w_all

end Alias29.U2752.Top.Mem
