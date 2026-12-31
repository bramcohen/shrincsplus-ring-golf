import Top2752ScanLoopB
import Top2752ScanPairWide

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

#print axioms own_area_w
#print axioms own_not_writes_w
#print axioms partner_step_w
#print axioms HeldW.keep24
#print axioms HeldW.ins

end Alias29.U2752.Top.Mem
