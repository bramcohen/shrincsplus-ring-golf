import Top2752ScanMoreB
import Top2752ScanTips
import Top2752ScanFill

/-!
# The lazy reads of a join in recovery mode, as a loop

Status: proves that the shared HT3 code simulates `moreB` at a nonroot join in recovery mode from
`seek` with CUR = 0 (`claim0_all`) and from `have` (`claimH_all`); not shown: the entry from the
first pass's cursor and the combine after `full`.

Definitions.
* `Ch`: the children's data. Frame `2P` holds `X ++ tX` and frame `2P + 1` holds `Y ++ tY`, of
  which COMPLETE marks `X` and `Y`.
* `Held T P K m es`: `Env m T P`, frame `P` holds `es`, the children hold their lists, and COMPLETE
  of each child marks its complete list.
* `runB P K` = `moreB P (capAt P) (X ++ tX) (Y ++ tY) X Y`.
* `mu P K es s` = `(capAt P - |es|) + (|X| + |Y| - s)`, the fuel the loop uses.
* `unitB P K` = `100 + 4·(cX + cY) + 7·capAt P`.
* `LoopOut`: the run ends at `full` (`TopCombine.loc b 300`) with x4 = frame `P`, x7 = 1, `Held`
  for the result, the registers outside `visitRegs` kept and memory kept outside the writes of
  frame `P` and its word 24.

Statements, for `2 ≤ P < 412` and fuel `f ≥ mu`:
* `claim0_all`: at `seek` with x4 = frame `P`, x7 = 1, CUR = 0 and STEP = `s`, the machine simulates
  `runB P K f es s []` within `(2f + 1)·unitB` steps and ends with `LoopOut`.
* `claimH_all`: at `have` with `HaveB _ P t j`, STEP = `t < |X| + |Y|` and `|es| < capAt P`, it
  simulates `runB P K f es (t + 1)` on the queue of draw `t` from partner `j` within
  `(2f + 2)·unitB` steps and ends with `LoopOut`.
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

structure Ch where
  X : List Ent
  Y : List Ent
  tX : List Ent
  tY : List Ent
  lX : Nat → Ent → Nat × Nat
  lY : Nat → Ent → Nat × Nat
  cX : Nat
  cY : Nat

structure Held (T : Leaves) (P : Nat) (K : Ch) (m : MachineState) (es : List Ent) : Prop where
  env : Env m T P
  node : Node m P es (joinLR P) (capAt P)
  nX : Node m (2 * P) (K.X ++ K.tX) K.lX K.cX
  nY : Node m (2 * P + 1) (K.Y ++ K.tY) K.lY K.cY
  fX : compOf m (2 * P) = (lists (2 * P)).toNat + 32 * K.X.length
  fY : compOf m (2 * P + 1) = (lists (2 * P + 1)).toNat + 32 * K.Y.length
  capX : K.cX ≤ HT3.Frames.capacity (2 * P)
  capY : K.cY ≤ HT3.Frames.capacity (2 * P + 1)

def runB (P : Nat) (K : Ch) :=
  moreB P (capAt P) (K.X ++ K.tX) (K.Y ++ K.tY) K.X K.Y

def mu (P : Nat) (K : Ch) (es : List Ent) (s : Nat) : Nat :=
  (capAt P - es.length) + (K.X.length + K.Y.length - s)

def unitB (P : Nat) (K : Ch) : Nat := 100 + 4 * (K.cX + K.cY) + 7 * capAt P

structure LoopOut (b : Word) (T : Leaves) (P : Nat) (K : Ch) (s t : MachineState)
    (es : List Ent) : Prop where
  pc : t.pc = TopCombine.loc b 300
  frame : t.getReg .x4 = addr P
  mode : t.getReg .x7 = 1
  held : Held T P K t es
  regs : RegsPreserved visitRegs s t
  mem : ∀ p, ¬ Writes P (capAt P) p → p ≠ frameAt P 24 → t.getMem p = s.getMem p

theorem LoopOut.pre {T : Leaves} {P : Nat} {K : Ch} {s w t : MachineState} {es : List Ent}
    (h : LoopOut b T P K w t es) (regs : RegsPreserved visitRegs s w)
    (mem : ∀ p, ¬ Writes P (capAt P) p → p ≠ frameAt P 24 → w.getMem p = s.getMem p) :
    LoopOut b T P K s t es :=
  ⟨h.pc, h.frame, h.mode, h.held, fun r hr => (h.regs r hr).trans (regs r hr),
    fun p a e => (h.mem p a e).trans (mem p a e)⟩

/-! ### Frame facts -/

private theorem big3 : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem frame_ne {i j o o' : Nat} (hi : i < 824) (hj : j < 824) (ho : o < 64) (ho' : o' < 64)
    (h : i ≠ j ∨ o ≠ o') : frameAt i o ≠ frameAt j o' := fun e => by
  have := congrArg BitVec.toNat e
  rw [frame_nat hi ho, frame_nat hj ho'] at this
  omega

theorem node_keep24 {m m' : MachineState} {j c : Nat} {es : List Ent}
    {lr : Nat → Ent → Nat × Nat} (hj : j < 824) (hc : c ≤ HT3.Frames.capacity j)
    (same : ∀ p, p ≠ frameAt j 24 → m'.getMem p = m.getMem p) (h : Node m j es lr c) :
    Node m' j es lr c := by
  obtain ⟨L1, L2⟩ := big3 j hj
  have f24 := frame_nat hj (show 24 < 64 by decide)
  have f0 : m'.getMem (frameAt j 0) = m.getMem (frameAt j 0) :=
    same _ (frame_ne hj hj (by decide) (by decide) (Or.inr (by decide)))
  refine ⟨by rw [startOf, half, f0]; exact h.start, by rw [endOf, half, f0]; exact h.finish,
    h.bound, h.small, fun i hi => slot_congr (fun k hk => same _ ?_) (h.slots i hi)⟩
  intro e
  have := congrArg BitVec.toNat e
  have hb := h.bound
  rw [slot_nat (by omega) (by omega), f24] at this
  omega

theorem own_not_writes {i j c c' : Nat} (hi : i < 824) (hj : j < 824) (ne : i ≠ j)
    (hc : c ≤ HT3.Frames.capacity i) (hc' : c' ≤ HT3.Frames.capacity j) {p : Word}
    (h : Own i c p) : ¬ Writes j c' p := by
  obtain ⟨na, nb⟩ := own_area hi hj ne hc h
  rintro (b | e | ⟨a1, a2⟩)
  · exact nb b
  · exact na (Or.inl e)
  · exact na (Or.inr (Or.inr ⟨a1, by omega⟩))

theorem capAt_le {P : Nat} (hP : 2 ≤ P) : capAt P ≤ HT3.Frames.capacity P := by
  rw [capacity_eq hP]; exact le_rfl

theorem Held.keep24 {T : Leaves} {P : Nat} {K : Ch} {m m' : MachineState} {es : List Ent}
    (hP : 2 ≤ P) (hP2 : P < 412) (h : Held T P K m es)
    (regs : ∀ r ∈ portRegs, m'.getReg r = m.getReg r)
    (same : ∀ p, p ≠ frameAt P 24 → m'.getMem p = m.getMem p) : Held T P K m' es := by
  have P8 : P < 824 := by omega
  have f24 := frame_nat P8 (show 24 < 64 by decide)
  have t0 : (0x2008 : Word) ≠ frameAt P 24 := fun e => by
    have := congrArg BitVec.toNat e
    rw [f24, show (0x2008 : Word).toNat = 0x2008 from rfl] at this
    omega
  have kid (i c : Nat) (hi : i < 824) (ne : i ≠ P) (hc : c ≤ HT3.Frames.capacity i) (p : Word)
      (hp : Own i c p) : p ≠ frameAt P 24 := fun e =>
    (own_area hi P8 ne hc hp).1 (Or.inr (Or.inl e))
  refine ⟨h.env.keep le_rfl regs (fun p lo hi => same p (fun e => by rw [e, f24] at hi; omega))
      (fun i _ _ hi off ho => same _ (frame_ne hi P8 (by simp at ho; omega) (by decide)
        (Or.inr (by simp at ho; omega))))
      ((same _ t0).trans h.env.tree),
    node_keep24 P8 (capAt_le hP) same h.node,
    node_congr (fun p hp => same p (kid _ _ (by omega) (by omega) h.capX p hp)) h.nX,
    node_congr (fun p hp => same p (kid _ _ (by omega) (by omega) h.capY p hp)) h.nY,
    ?_, ?_, h.capX, h.capY⟩
  · show half m' (frameAt (2 * P) 40) 1 = _
    rw [half, same _ (frame_ne (by omega) P8 (by decide) (by decide) (Or.inl (by omega)))]
    exact h.fX
  · show half m' (frameAt (2 * P + 1) 40) 1 = _
    rw [half, same _ (frame_ne (by omega) P8 (by decide) (by decide) (Or.inl (by omega)))]
    exact h.fY

theorem Held.ins {T : Leaves} {P : Nat} {K : Ch} {m m' : MachineState} {es : List Ent} {e : Ent}
    (hP : 2 ≤ P) (hP2 : P < 412) (h : Held T P K m es)
    (ins : Inserted m m' P (capAt P) (joinLR P) es e) : Held T P K m' (es ++ [e]) := by
  have P8 : P < 824 := by omega
  have regs : RegsPreserved visitRegs m m' :=
    fun r hr => ins.regs r (fun h => hr (List.mem_append_left _ h))
  refine ⟨h.env.keep le_rfl (RegsPreserved.ports regs ports_visit)
      (fun p lo hi => ins.mem p (writes_low P8 lo hi))
      (fun i _ _ hi off ho => ins.mem _ (writes_static P8 hi ho)) (ins.tree.trans h.env.tree),
    ins.node,
    node_congr (fun p hp => ins.mem p
      (own_not_writes (by omega) P8 (by omega) h.capX (capAt_le hP) hp)) h.nX,
    node_congr (fun p hp => ins.mem p
      (own_not_writes (by omega) P8 (by omega) h.capY (capAt_le hP) hp)) h.nY,
    ?_, ?_, h.capX, h.capY⟩
  · show half m' (frameAt (2 * P) 40) 1 = _
    rw [half, ins.mem _ (writes_static P8 (show 2 * P < 824 by omega) (by simp))]
    exact h.fX
  · show half m' (frameAt (2 * P + 1) 40) 1 = _
    rw [half, ins.mem _ (writes_static P8 (show 2 * P + 1 < 824 by omega) (by simp))]
    exact h.fY

theorem step_cur_eq {m m' : MachineState} {P : Nat}
    (h : m'.getMem (frameAt P 24) = m.getMem (frameAt P 24)) :
    stepOf m' P = stepOf m P ∧ curOf m' P = curOf m P :=
  ⟨by rw [stepOf, half, h]; rfl, by rw [curOf, half, h]; rfl⟩

theorem kept_visit {s t : MachineState} (k : TopSeek.Kept s t) : RegsPreserved visitRegs s t :=
  fun r hr => k.regs r (fun h => hr (List.mem_append_right _ h))

theorem scratch_visit {s t : MachineState} (k : RegsPreserved TopSeek.scratch s t) :
    RegsPreserved visitRegs s t :=
  fun r hr => k r (fun h => hr (List.mem_append_right _ h))

/-! ### The model -/

section
variable {j n : Nat} {le re X Y es : List Ent} {s : Nat} {q : List (Nat × Nat)}

theorem moreB_full (f : Nat) (h : n ≤ es.length) : moreB j n le re X Y f es s q = pure es := by
  cases f with
  | zero => rfl
  | succ f => simp only [moreB, if_pos h]

theorem moreB_done (f : Nat) (h : X.length + Y.length ≤ s) :
    moreB j n le re X Y f es s [] = pure es := by
  cases f with
  | zero => rfl
  | succ f =>
    simp only [moreB]
    split_ifs with h1 h2 <;> first | rfl | omega

theorem moreB_draw (f : Nat) (h1 : ¬ n ≤ es.length) (h2 : s < X.length + Y.length) :
    moreB j n le re X Y (f + 1) es s [] = moreB j n le re X Y f es (s + 1) (newP j X Y s) := by
  simp only [moreB, if_neg h1, if_pos h2]

theorem moreB_ask (f : Nat) (h1 : ¬ n ≤ es.length) (p : Nat × Nat) :
    moreB j n le re X Y (f + 1) es s (p :: q) =
      (askB j le re p >>= fun e => moreB j n le re X Y f (es ++ [e]) s q) := by
  simp only [moreB, if_neg h1]

end

theorem askB_eq (j : Nat) (le re : List Ent) (p : Nat × Nat) :
    askB j le re p = askP j (.tip le) (.tip re) p := rfl

/-! ### The loop -/

def Claim0 (im : Image) (b : Word) (T : Leaves) (P : Nat) (K : Ch) (f : Nat) : Prop :=
  ∀ (s : MachineState) (es : List Ent) (sm : Nat),
    s.pc = TopCombine.loc b 141 → s.getReg .x4 = addr P → s.getReg .x7 = 1 → Held T P K s es →
    curOf s P = 0 → stepOf s P = sm → mu P K es sm ≤ f →
    SimRun im s (runB P K f es sm []) ((2 * f + 1) * unitB P K)
      (fun t es' c => LoopOut b T P K s t es' ∧ Fair c)

def ClaimH (im : Image) (b : Word) (T : Leaves) (P : Nat) (K : Ch) (f : Nat) : Prop :=
  ∀ (s : MachineState) (es : List Ent) (t j : Nat),
    s.pc = loc (TopCombine.loc b 141) 24 → HaveB s P t j → Held T P K s es → stepOf s P = t →
    j ≤ partners t → j ≤ (if t % 2 = 0 then K.Y.length else K.X.length) →
    t < K.X.length + K.Y.length → es.length < capAt P → mu P K es (t + 1) ≤ f →
    SimRun im s (runB P K f es (t + 1)
        ((newP P K.X K.Y t).filter fun p => decide (j ≤ partnerIdx t p)))
      ((2 * f + 2) * unitB P K) (fun u es' c => LoopOut b T P K s u es' ∧ Fair c)

/-- `seek` at a full frame goes to `full`. -/
theorem full_exit (c : HT3.Matched.Blocks im b) {T : Leaves} {P : Nat} {K : Ch} (hP : 2 ≤ P)
    (hP2 : P < 412) {s : MachineState} {es : List Ent} (pc : s.pc = TopCombine.loc b 141)
    (p4 : s.getReg .x4 = addr P) (p7 : s.getReg .x7 = 1) (h : Held T P K s es)
    (full : capAt P ≤ es.length) :
    SimRun im s (pure es : OracleComp HashSpec (List Ent)) 4
      (fun t es' c => LoopOut b T P K s t es' ∧ Fair c) := by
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
    kept_visit k, fun p _ _ => m0 p⟩, fair_steps run⟩

theorem claim0_of (c : HT3.Matched.Blocks im b) (T : Leaves) {P : Nat} (K : Ch) (hP : 2 ≤ P)
    (hP2 : P < 412) {f : Nat} (ih : ∀ f', f = f' + 1 → ClaimH im b T P K f') :
    Claim0 im b T P K f := by
  intro s es sm pc p4 p7 h c0 st hm
  have U1 : unitB P K = 100 + 4 * (K.cX + K.cY) + 7 * capAt P := rfl
  have e0 : unitB P K ≤ (2 * f + 1) * unitB P K := Nat.le_mul_of_pos_left _ (by omega)
  by_cases full : capAt P ≤ es.length
  · rw [runB, moreB_full f full]
    exact (full_exit c hP hP2 pc p4 p7 h full).conseq (by omega) (fun _ _ _ h _ => h)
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
    exact ⟨⟨u2pc.trans (full_pc b), u24, u27, h2, regs12, fun p _ _ => mem12 p⟩, fair_steps run⟩
  obtain ⟨u2pc, hv⟩ := hhave (by rw [st1, st]; omega)
  rw [st1, st] at hv
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by unfold mu at hm; omega⟩
  have rest := ih f' rfl u2 es sm 0 u2pc hv h2 s2 (Nat.zero_le _) (Nat.zero_le _) (by omega)
    (by omega) (by unfold mu at hm ⊢; omega)
  rw [filter_zero] at rest
  rw [runB, moreB_draw f' full (by omega)]
  have e : (2 * (f' + 1) + 1) * unitB P K = (2 * f' + 2) * unitB P K + unitB P K := by ring
  refine (SimRun.steps_then run rest).conseq (by omega) ?_
  rintro u es' cost ⟨c', ⟨o, fc⟩, -, ec⟩ -
  exact ⟨o.pre regs12 (fun p _ _ => mem12 p), by rw [ec]; exact (fair_steps run).add fc⟩

theorem claimH_of (c : HT3.Matched.Blocks im b) (T : Leaves) {P : Nat} (K : Ch) (hP : 2 ≤ P)
    (hP2 : P < 412) {f : Nat} (ih : ∀ f', f = f' + 1 → ClaimH im b T P K f') :
    ClaimH im b T P K f := by
  intro s es t j pc hv h st hj hj' ht hlen hm
  have h0 := claim0_of c T K hP hP2 ih
  obtain ⟨A1, A2⟩ := big3 (2 * P) (by omega)
  obtain ⟨B1, B2⟩ := big3 (2 * P + 1) (by omega)
  have bX := h.nX.bound
  have bY := h.nY.bound
  simp only [List.length_append] at bX bY
  have hcX := h.capX
  have hcY := h.capY
  have pt : partners t ≤ K.cX + K.cY := by unfold partners; omega
  have U1 : unitB P K = 100 + 4 * (K.cX + K.cY) + 7 * capAt P := rfl
  obtain ⟨w, n, run, hn, w4, regs, mem, res⟩ := partner_step_b c.scan pc (by omega) hP2 hv
    h.nX h.nY h.fX h.fY h.capX h.capY (by omega) hj hj'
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
    rintro u es' cost ⟨c', ⟨o, fc⟩, -, ec⟩ -
    exact ⟨o.pre (scratch_visit regs) memW, by rw [ec]; exact (fair_steps run).add fc⟩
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
      (P₂ := fun _ _ _ u es' c => LoopOut b T P K w u es' ∧ Fair c)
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
      refine (full_exit c hP hP2 pc' ins.frame w'7 h' full').conseq (by omega) ?_
      rintro u es' cost ⟨o, fc⟩ -
      exact ⟨o.pre regsI memI, fc⟩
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
    rintro u es' cost ⟨c', ⟨o, fc⟩, -, e2⟩ -
    refine ⟨(o.pre (fun r hr => ((kept_visit k2) r hr).trans ((kept_visit k1) r hr))
      (fun p _ _ => (m2 p).trans (m1 p))).pre regsI memI, ?_⟩
    rw [e2]; exact (fair_steps run12).add fc
  · rintro u es' cost ⟨c', ⟨w', e, c₁, c₂, ⟨-, -, kk, hk, ce⟩, -, ⟨o, f2⟩, -, e2⟩, -, e3⟩ -
    refine ⟨o.pre (scratch_visit regs) memW, ?_⟩
    rw [e3, e2, ce]
    exact (fair_steps run).add (Fair.add (fair_cost (by omega) (by omega)) f2)

theorem claimH_all (c : HT3.Matched.Blocks im b) (T : Leaves) {P : Nat} (K : Ch) (hP : 2 ≤ P)
    (hP2 : P < 412) : ∀ f, ClaimH im b T P K f
  | 0 => claimH_of c T K hP hP2 (fun f' h => absurd h (by omega))
  | f + 1 => claimH_of c T K hP hP2 (fun f' h => by
      obtain rfl : f = f' := by omega
      exact claimH_all c T K hP hP2 f)

theorem claim0_all (c : HT3.Matched.Blocks im b) (T : Leaves) {P : Nat} (K : Ch) (hP : 2 ≤ P)
    (hP2 : P < 412) (f : Nat) : Claim0 im b T P K f :=
  claim0_of c T K hP hP2 (fun f' _ => claimH_all c T K hP hP2 f')

#print axioms Held.keep24
#print axioms Held.ins
#print axioms moreB_full
#print axioms moreB_done
#print axioms moreB_draw
#print axioms moreB_ask
#print axioms full_exit
#print axioms claimH_all
#print axioms claim0_all

end Alias29.U2752.Top.Mem
