import Top2752ScanLoopW

/-! The two phase induction of docs/reduction/LogCapMeter2752.md.
Specializes the wide loop in Top2752ScanLoopW. -/
namespace Alias29.U2752.Top.Mem.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (loc)
set_option autoImplicit false

set_option maxHeartbeats 2000000
set_option maxRecDepth 8500
variable {im : Image} {b : Word}

def ExactCost (c : ExecCost) : Prop := c.cycles = c.steps + 147*c.blocks ∧ 6*c.blocks ≤ c.steps

theorem ExactCost.add {c d : ExecCost} (a : ExactCost c) (e : ExactCost d) :
    ExactCost (c.add d) := by
  unfold ExactCost at *
  simp only [ExecCost.add]
  omega

theorem straight {s t : MachineState} {k : ℕ} (_ : Steps im s k k t) :
    ExactCost ⟨k,k,0,0⟩ := by simp [ExactCost]

theorem pair_charge (k : ℕ) : ExactCost ⟨43+k,190+k,1,1⟩ := by
  unfold ExactCost
  dsimp only
  omega

def unitCost (P : ℕ) (K : Ch) := 200 + 4 * (K.X.length + K.Y.length) + 7 * capAt P

private theorem big3 : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

def Claim0W (im : Image) (b : Word) (T : Leaves) (P : Nat) (K : Ch) (f : Nat) : Prop :=
  ∀ (s : MachineState) (es : List Ent) (sm : Nat),
    s.pc = TopCombine.loc b 141 → s.getReg .x4 = addr P → s.getReg .x7 = 1 → HeldW T P K s es →
    curOf s P = 0 → stepOf s P = sm → mu P K es sm ≤ f →
    SimRun im s (runB P K f es sm []) (f * unitCost P K + 100)
      (fun t es' c => LoopOutW b T P K s t es' ∧ ExactCost c ∧ es.length + c.blocks = es'.length)

def ClaimHW (im : Image) (b : Word) (T : Leaves) (P : Nat) (K : Ch) (f : Nat) : Prop :=
  ∀ (s : MachineState) (es : List Ent) (t j : Nat),
    s.pc = loc (TopCombine.loc b 141) 24 → HaveB s P t j → HeldW T P K s es → stepOf s P = t →
    j ≤ partners t → j ≤ (if t % 2 = 0 then K.Y.length else K.X.length) →
    t < K.X.length + K.Y.length → es.length < capAt P → mu P K es (t + 1) ≤ f →
    SimRun im s (runB P K f es (t + 1)
        ((newP P K.X K.Y t).filter fun p => decide (j ≤ partnerIdx t p)))
      ((f + 1) * unitCost P K)
      (fun u es' c => LoopOutW b T P K s u es' ∧ ExactCost c ∧ es.length + c.blocks = es'.length)

/-- `seek` at a full frame goes to `full`. -/
theorem full_exit_w (c : HT3.Matched.Blocks im b) {T : Leaves} {P : Nat} {K : Ch} (hP : 2 ≤ P)
    (hP2 : P < 412) {s : MachineState} {es : List Ent} (pc : s.pc = TopCombine.loc b 141)
    (p4 : s.getReg .x4 = addr P) (p7 : s.getReg .x7 = 1) (h : HeldW T P K s es)
    (full : capAt P ≤ es.length) :
    SimRun im s (pure es : OracleComp HashSpec (List Ent)) 4
      (fun t es' c => LoopOutW b T P K s t es' ∧ ExactCost c ∧ es.length + c.blocks = es'.length) := by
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
    kept_visit k, fun p _ _ => m0 p⟩, straight run, rfl⟩

theorem claim0w_of (c : HT3.Matched.Blocks im b) (T : Leaves) {P : Nat} (K : Ch) (hP : 2 ≤ P)
    (hP2 : P < 412) {f : Nat} (ih : ∀ f', f = f' + 1 → ClaimHW im b T P K f') :
    Claim0W im b T P K f := by
  intro s es sm pc p4 p7 h c0 st hm
  have U1 : unitCost P K = 200 + 4 * (K.X.length + K.Y.length) + 7 * capAt P := rfl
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
    exact ⟨⟨u2pc.trans (full_pc b), u24, u27, h2, regs12, fun p _ _ => mem12 p⟩, straight run, rfl⟩
  obtain ⟨u2pc, hv⟩ := hhave (by rw [st1, st]; omega)
  rw [st1, st] at hv
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by unfold mu at hm; omega⟩
  have rest := ih f' rfl u2 es sm 0 u2pc hv h2 s2 (Nat.zero_le _) (Nat.zero_le _) (by omega)
    (by omega) (by unfold mu at hm ⊢; omega)
  rw [filter_zero] at rest
  rw [runB, moreB_draw f' full (by omega)]
  refine (SimRun.steps_then run rest).conseq (by omega) ?_
  rintro u es' cost ⟨c', ⟨o, fc, counted⟩, -, ec⟩ -
  exact ⟨o.pre regs12 (fun p _ _ => mem12 p), by rw [ec]; exact (straight run).add fc,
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
  have pt : partners t ≤ K.X.length + K.Y.length := by unfold partners; omega
  have U1 : unitCost P K = 200 + 4 * (K.X.length + K.Y.length) + 7 * capAt P := rfl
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
    have e : (f + 1) * unitCost P K = f * unitCost P K + unitCost P K := by ring
    refine (SimRun.steps_then run rest).conseq (by omega) ?_
    rintro u es' cost ⟨c', ⟨o, fc, counted⟩, -, ec⟩ -
    exact ⟨o.pre (scratch_visit regs) memW, by rw [ec]; exact (straight run).add fc,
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
  have e : ((f' + 1) + 1) * unitCost P K = (f' + 1) * unitCost P K + unitCost P K := by ring
  refine (SimRun.steps_then run (SimRun.bind pr
      (P₂ := fun _ _ _ u es' c => LoopOutW b T P K w u es' ∧ ExactCost c ∧
        es.length + 1 + c.blocks = es'.length)
      (m₂ := 15 + (f' + 1) * unitCost P K) ?_)).conseq (by omega) ?_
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
    · rw [e2]; exact (straight run12).add fc
    · simpa only [e2, ExecCost.add, Nat.zero_add, List.length_append, List.length_singleton]
        using counted
  · rintro u es' cost ⟨c', ⟨w', e, c₁, c₂, ⟨-, -, kk, hk, ce⟩, -, ⟨o, f2, counted⟩, -, e2⟩, -, e3⟩ -
    rw [e3, e2, ce]
    refine ⟨o.pre (scratch_visit regs) memW, ?_, ?_⟩
    · exact (straight run).add (ExactCost.add (pair_charge kk) f2)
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

#print axioms ExactCost.add
#print axioms straight
#print axioms pair_charge
#print axioms full_exit_w
#print axioms claimHw_all
#print axioms claim0w_all
end Alias29.U2752.Top.Mem.Meter
