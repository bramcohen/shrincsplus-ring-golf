import Top2752ScanUseTurn
import Top2752ScanUseModel

/-!
# The list pairing loop of a join in the retry pass

Status: proves that the machine loop of the combine of join `P`, from `right_out`
(`TopCombine.loc b 324`) to `filter` (`loc b 351`), follows the list model `useB` over the pairs
still to walk; not shown: the entry from `loc b 300` and the finish at 351.

Definitions.
* `loopRegs`: `tipRegs` with x29 and x31, the registers the loop may change.
* `turns Lu Ru i j`: the turns left from row `i`, column `j`; `turnB P`: steps per turn at most.
* `UseOut`: the state at the end of the loop: at 351, `CombAt` with the model's lists, the
  words of `Away P` and the registers outside `loopRegs` kept, a fair cost.

Statement (`use_loop`), for `2 ≤ P < 412`. From `CombAt` at 324 with the cursor at row
`i < |Lu|`, column `j ≤ |Ru|`, room in the output and `|es| ≤ |F| + |out|`, the run simulates
`useB P le re F ((pairsFrom P le re Lu Ru i j).take (cap P - |out|)) es out` within
`turns · turnB P` steps and ends in `UseOut`. At each label hit the machine searches the
complete prefix `F` (the first `|F|` records) for the pair; a first match `l` is reused, as
`F.findIdx? = some l`, and no match makes a new record, as `findIdx? = none`.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false

variable {im : Image} {b : Word}

theorem sim_bind_flat {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun im s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun im t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun im s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

/-- The registers the loop may change. -/
def loopRegs : List Reg := tipRegs ++ [.x29, .x31]

/-- The turns left from row `i`, column `j`. -/
def turns (Lu Ru : List Nat) (i j : Nat) : Nat := (Lu.length - i) * (Ru.length + 1) - j

/-- Steps per turn at most. -/
def turnB (P : Nat) : Nat := 28 * HT3.Frames.capacity P + 74

theorem turns_col {Lu Ru : List Nat} {i j : Nat} (hi : i < Lu.length) (hj : j ≤ Ru.length) :
    1 ≤ turns Lu Ru i j ∧ turns Lu Ru i (j + 1) + 1 = turns Lu Ru i j := by
  unfold turns
  have : Ru.length + 1 ≤ (Lu.length - i) * (Ru.length + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  generalize (Lu.length - i) * (Ru.length + 1) = M at *
  omega

theorem turns_row {Lu Ru : List Nat} {i : Nat} (hi : i + 1 < Lu.length) :
    turns Lu Ru (i + 1) 0 + 1 = turns Lu Ru i Ru.length := by
  unfold turns
  rw [show Lu.length - i = (Lu.length - (i + 1)) + 1 by omega, Nat.succ_mul]
  generalize (Lu.length - (i + 1)) * (Ru.length + 1) = M
  omega

structure UseOut (b : Word) (T : Leaves) (P : Nat) (F le re : List Ent)
    (lx ly : Nat → Ent → Nat × Nat) (cx cy : Nat) (Lu Ru : List Nat) (t u : MachineState)
    (r : List Ent × List Nat) (cost : ExecCost) : Prop where
  pc : u.pc = TopCombine.loc b 351
  comb : CombAt T P F le re lx ly cx cy Lu Ru u r.1 r.2
  grow : r.1.length ≤ F.length + r.2.length
  regs : RegsPreserved loopRegs t u
  mem : ∀ p, Away P p → u.getMem p = t.getMem p
  fair : Fair cost

variable {T : Leaves} {P : Nat} {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat}
  {cx cy : Nat} {Lu Ru : List Nat}

theorem UseOut.pre {t t' u : MachineState} {r : List Ent × List Nat} {c0 c' : ExecCost}
    (h : UseOut b T P F le re lx ly cx cy Lu Ru t' u r c') (regs : RegsPreserved loopRegs t t')
    (mem : ∀ p, Away P p → t'.getMem p = t.getMem p) (f0 : Fair c0) :
    UseOut b T P F le re lx ly cx cy Lu Ru t u r (c0.add c') :=
  ⟨h.pc, h.comb, h.grow, regs.trans h.regs (fun _ e => e) (fun _ e => e),
    fun p hp => (h.mem p hp).trans (mem p hp), Fair.add f0 h.fair⟩

theorem clob_loop : ∀ r ∈ clob, r ∈ loopRegs := by decide

theorem tip_loop : ∀ r ∈ tipRegs, r ∈ loopRegs := by decide

theorem away_puts (hP2 : P < 412) {s : MachineState} {k : Nat}
    (hk : k < HT3.Frames.capacity P) (v x : Nat) {p : Word} (hp : Away P p) :
    (TopBatch.put (TopBatch.put s (outAt P + 4 * k) v) (0x92000 + 64 * P + 52) x).getMem p =
      s.getMem p := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  obtain ⟨-, w1, w2⟩ := hp
  have vpos : TopBatch.Valid (outAt P + 4 * k) := ⟨by omega, by omega⟩
  have vu : TopBatch.Valid (0x92000 + 64 * P + 52) := ⟨by omega, by omega⟩
  rw [TopBatch.mem_other _ _ vu p (by omega), TopBatch.mem_other _ _ vpos p (by omega)]

theorem use_loop (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) :
    ∀ (n : Nat) {t : MachineState} {es : List Ent} {out : List Nat} {i j : Nat},
    turns Lu Ru i j ≤ n → CombAt T P F le re lx ly cx cy Lu Ru t es out →
    t.pc = TopCombine.loc b 324 → out.length < HT3.Frames.capacity P →
    es.length ≤ F.length + out.length → i < Lu.length → j ≤ Ru.length →
    t.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i) →
    t.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * j) →
    SimRun im t (useB P le re F ((pairsFrom P le re Lu Ru i j).take
        (HT3.Frames.capacity P - out.length)) es out) (n * turnB P)
      (fun u r cost => UseOut b T P F le re lx ly cx cy Lu Ru t u r cost) := by
  intro n
  induction n with
  | zero =>
    intro t es out i j hn _ _ _ _ hi hj _ _
    have := (turns_col (Ru := Ru) hi hj).1
    omega
  | succ n ih =>
    intro t es out i j hn h pc room grow hi hj x29 x31
    have P8 : P < 824 := by omega
    have fcap := h.fcap
    have plen := h.pre.length_le
    have hB : 7 * HT3.Frames.capacity P + 16 + 58 + 14 * HT3.Frames.capacity P ≤ turnB P := by
      unfold turnB; omega
    rw [Nat.succ_mul]
    have cur := h.cursor hP hP2 room hi hj x29 x31
    have len : (itemsOf t P out).length = out.length := by simp [itemsOf]
    by_cases live : j < Ru.length
    · have tc := (turns_col (Lu := Lu) (Ru := Ru) hi hj).2
      have gd : Lu.getD i 0 = Lu[i] := List.getD_eq_getElem _ _ hi
      by_cases hit : TopCombine.label t .x29 = TopCombine.label t .x31
      · have ag := (label_iff hP hP2 h.kl h.kr i j hi live x29 x31).mp hit
        rw [pairs_hit live (by rw [gd]; exact ag), gd]
        obtain ⟨n0, hn0⟩ : ∃ n0, HT3.Frames.capacity P - out.length = n0 + 1 :=
          ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
        rw [hn0, List.take_succ_cons]
        obtain ⟨u, query, res⟩ := hit_step c.batch pc cur live hit
        have li := h.kl.idx _ (List.getElem_mem hi)
        have rj := h.kr.idx _ (List.getElem_mem live)
        have bl := h.kl.node.bound
        have br := h.kr.node.bound
        have cl := h.kl.cap
        have cr := h.kr.cap
        have W2 := wideL (2 * P) (by omega)
        have W3 := wideL (2 * P + 1) (by omega)
        have h17 : u.getReg .x17 = TopBatch.w (ptrP (2 * P) Lu[i]) := by
          rw [query.left]; congr 1; exact (kid_row hP2 (.inl rfl) h.kl i hi).1
        have h18 : u.getReg .x18 = TopBatch.w (ptrP (2 * P + 1) Ru[j]) := by
          rw [query.right]; congr 1; exact (kid_row hP2 (.inr rfl) h.kr j live).1
        have nodeU : Node u P es (joinLR P) (2 * HT3.Frames.capacity P) :=
          node_congr (fun p _ => getMem_of_mem query.mem p) h.node
        have agr (k : Nat) (hk : k < F.length) :
            TopCombine.agrees u (TopCombine.slot u k) ↔
              ((fun e : Ent => e.li == Lu[i] && e.ri == Ru[j]) F[k]) = true := by
          rw [h.pre.getElem hk]
          exact agrees_iff hP2 nodeU le_rfl h.small (by omega) (by omega) (by omega)
            query.start h17 h18
        rcases res with ⟨t1, k, run, kb, miss, pc1, cur1, mem1, regs1, x17, x18⟩ |
            ⟨t1, k, l, run, kb, lt, prev, ok, regs1, mem1, pcs⟩
        · -- no old record: a new one
          have kb' : k ≤ 7 * F.length + 16 := kb
          have fn : F.findIdx? (fun e => e.li == Lu[i] && e.ri == Ru[j]) = none :=
            findIdx_none _ F (fun k hk => Bool.eq_false_iff.mpr
              (fun e => (miss k hk).2 ((agr k hk).mpr e)))
          rw [useB_new fn]
          have h1 := h.keep mem1 regs1
          have fresh := fresh_turn c hP hP2 h1 pc1 room (by omega) hi live
            (x17.trans (by congr 1; exact (kid_row hP2 (.inl rfl) h.kl i hi).1))
            (x18.trans (by congr 1; exact (kid_row hP2 (.inr rfl) h.kr j live).1))
            cur1.left cur1.right
          refine (SimRun.steps_then run (sim_bind_flat (m₂ := n * turnB P)
            (Q := fun u r cost => UseOut b T P F le re lx ly cx cy Lu Ru t1 u r cost)
            fresh ?_)).conseq (by omega) ?_
          · rintro t2 e c1 ⟨h2, -, -, x29b, x31b, regs2, mem2, pcs, fair1⟩ -
            have regsL : RegsPreserved loopRegs t1 t2 :=
              fun r hr => regs2 r (fun hm => hr (tip_loop r hm))
            rcases pcs with ⟨pc2, room2⟩ | ⟨pc2, full2⟩
            · rw [show n0 = HT3.Frames.capacity P - (out ++ [es.length]).length by simp; omega]
              refine (ih (show turns Lu Ru i (j + 1) ≤ n by omega) h2 pc2 (by simp; omega)
                (by simp; omega) hi (by omega)
                (x29b.trans cur1.left) (x31b.trans cur1.right)).conseq le_rfl ?_
              intro u r c2 hl _
              exact hl.pre regsL mem2 fair1
            · rw [show n0 = 0 by omega, List.take_zero, useB_nil]
              refine (SimRun.of_steps_val (es ++ [e], out ++ [es.length]) (.refl t2)).conseq
                (Nat.zero_le _) ?_
              rintro u r c2 ⟨rfl, rfl, rfl⟩ -
              exact ⟨pc2, h2, by simp; omega, regsL, mem2,
                Fair.add fair1 (fair_cost (by omega) (by omega))⟩
          · rintro u r cost ⟨c', hl, -, rfl⟩ -
            exact hl.pre (fun r hr => regs1 r (fun hm => hr (clob_loop r hm)))
              (fun p _ => getMem_of_mem mem1 p) (fair_steps run)
        · -- the first old record `l` is reused
          have kb' : k ≤ 7 * F.length + 16 := kb
          have lt : l < F.length := lt
          have fs : F.findIdx? (fun e => e.li == Lu[i] && e.ri == Ru[j]) = some l :=
            findIdx_some _ F l lt ((agr l lt).mp ok) (fun k hk => Bool.eq_false_iff.mpr
              (fun e => (prev k hk).2 ((agr k (by omega)).mpr e)))
          rw [useB_reuse fs]
          have mem1' : t1.mem = (TopBatch.put (TopBatch.put t (outAt P + 4 * out.length)
              (ptrP P l)) (0x92000 + 64 * P + 52) (outAt P + 4 * out.length + 4)).mem := by
            rw [mem1]; simp only [TopBatch.Next.Layout.pos, len]; rfl
          have h1 := h.put2 hP hP2 room (l := l) (by omega) mem1' regs1
          have memA : ∀ p, Away P p → t1.getMem p = t.getMem p := fun p hp => by
            rw [getMem_of_mem mem1' p]; exact away_puts hP2 room _ _ hp
          have regsL : RegsPreserved loopRegs t t1 :=
            fun r hr => regs1 r (fun hm => hr (clob_loop r hm))
          rcases pcs with ⟨pc1, room1, x29', x31'⟩ | ⟨pc1, full1⟩
          · rw [len] at room1
            rw [show n0 = HT3.Frames.capacity P - (out ++ [l]).length by simp; omega]
            refine (SimRun.steps_then run (ih (show turns Lu Ru i (j + 1) ≤ n by omega) h1 pc1
              (by simp; exact room1)
              (by simp; omega) hi (by omega) x29' x31')).conseq (by omega) ?_
            rintro u r cost ⟨c', hl, -, rfl⟩ -
            exact hl.pre regsL memA (fair_steps run)
          · rw [len] at full1
            have full1 : out.length + 1 = HT3.Frames.capacity P := full1
            rw [show n0 = 0 by omega, List.take_zero, useB_nil]
            refine (SimRun.of_steps_val (es, out ++ [l]) run).conseq (by omega) ?_
            rintro u r cost ⟨rfl, rfl, rfl⟩ -
            exact ⟨pc1, h1, by simp; omega, regsL, memA, fair_steps run⟩
      · -- the labels differ: the next column
        have ag : agree P (atE le Lu[i]) (atE re Ru[j]) = false :=
          Bool.eq_false_iff.mpr (fun e => hit ((label_iff hP hP2 h.kl h.kr i j hi live x29
            x31).mpr e))
        rw [pairs_miss live (by rw [gd]; exact ag)]
        obtain ⟨v, cmp, atNext, regs, mem, -, -, here⟩ :=
          TopBatch.Next.compare_one c.batch pc cur live
        rw [if_pos (bne_iff_ne.mpr hit)] at here
        refine (SimRun.steps_then cmp (ih (show turns Lu Ru i (j + 1) ≤ n by omega)
          (h.keep mem regs) here room grow hi live
          atNext.left atNext.right)).conseq (by omega) ?_
        rintro u r cost ⟨c', hl, -, rfl⟩ -
        exact hl.pre (fun r hr => regs r (fun hm => hr (clob_loop r hm)))
          (fun p _ => getMem_of_mem mem p) (fair_steps cmp)
    · have stop : j = Ru.length := by omega
      subst stop
      obtain ⟨v, regs, mem, res⟩ := TopBatch.Next.end_row c.batch pc cur rfl
      have regsL : RegsPreserved loopRegs t v :=
        fun r hr => regs r (fun hm => hr (clob_loop r hm))
      rcases res with ⟨done, st, here, -⟩ | ⟨more, st, here, cur1⟩
      · have done : i + 1 = Lu.length := done
        rw [pairs_last le_rfl (by omega), List.take_nil, useB_nil]
        refine (SimRun.of_steps_val (es, out) st).conseq (by omega) ?_
        rintro u r cost ⟨rfl, rfl, rfl⟩ -
        exact ⟨here, h.keep mem regs, grow, regsL, fun p _ => getMem_of_mem mem p,
          fair_steps st⟩
      · have tr := turns_row (Ru := Ru) more
        rw [pairs_row le_rfl more]
        refine (SimRun.steps_then st (ih (show turns Lu Ru (i + 1) 0 ≤ n by omega)
          (h.keep mem regs) here room grow more
          (Nat.zero_le _) cur1.left cur1.right)).conseq (by omega) ?_
        rintro u r cost ⟨c', hl, -, rfl⟩ -
        exact hl.pre regsL (fun p _ => getMem_of_mem mem p) (fair_steps st)

def hitB (P : Nat) : Nat := 21 * HT3.Frames.capacity P + 74

theorem use_tight (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) :
    ∀ (n : Nat) {t : MachineState} {es : List Ent} {out : List Nat} {i j : Nat},
    turns Lu Ru i j ≤ n → CombAt T P F le re lx ly cx cy Lu Ru t es out →
    t.pc = TopCombine.loc b 324 → out.length < HT3.Frames.capacity P →
    es.length ≤ F.length + out.length → i < Lu.length → j ≤ Ru.length →
    t.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i) →
    t.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * j) →
    SimRun im t (useB P le re F ((pairsFrom P le re Lu Ru i j).take
        (HT3.Frames.capacity P - out.length)) es out)
        (8 * turns Lu Ru i j + hitB P * (HT3.Frames.capacity P - out.length))
      (fun u r cost => UseOut b T P F le re lx ly cx cy Lu Ru t u r cost ∧
        cost.blocks + out.length ≤ r.2.length) := by
  intro n
  induction n with
  | zero =>
    intro t es out i j hn _ _ _ _ hi hj _ _
    have := (turns_col (Ru := Ru) hi hj).1
    omega
  | succ n ih =>
    intro t es out i j hn h pc room grow hi hj x29 x31
    have P8 : P < 824 := by omega
    have fcap := h.fcap
    have plen := h.pre.length_le
    have hB : hitB P = 21 * HT3.Frames.capacity P + 74 := rfl
    have cur := h.cursor hP hP2 room hi hj x29 x31
    have len : (itemsOf t P out).length = out.length := by simp [itemsOf]
    obtain ⟨R0, hR0⟩ : ∃ R0, HT3.Frames.capacity P - out.length = R0 + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have eR : hitB P * (R0 + 1) = hitB P * R0 + hitB P := Nat.mul_succ _ _
    rw [hR0, eR]
    by_cases live : j < Ru.length
    · have tc := (turns_col (Lu := Lu) (Ru := Ru) hi hj).2
      have gd : Lu.getD i 0 = Lu[i] := List.getD_eq_getElem _ _ hi
      by_cases hit : TopCombine.label t .x29 = TopCombine.label t .x31
      · have ag := (label_iff hP hP2 h.kl h.kr i j hi live x29 x31).mp hit
        rw [pairs_hit live (by rw [gd]; exact ag), gd, List.take_succ_cons]
        obtain ⟨u, query, res⟩ := hit_step c.batch pc cur live hit
        have li := h.kl.idx _ (List.getElem_mem hi)
        have rj := h.kr.idx _ (List.getElem_mem live)
        have bl := h.kl.node.bound
        have br := h.kr.node.bound
        have cl := h.kl.cap
        have cr := h.kr.cap
        have W2 := wideL (2 * P) (by omega)
        have W3 := wideL (2 * P + 1) (by omega)
        have h17 : u.getReg .x17 = TopBatch.w (ptrP (2 * P) Lu[i]) := by
          rw [query.left]; congr 1; exact (kid_row hP2 (.inl rfl) h.kl i hi).1
        have h18 : u.getReg .x18 = TopBatch.w (ptrP (2 * P + 1) Ru[j]) := by
          rw [query.right]; congr 1; exact (kid_row hP2 (.inr rfl) h.kr j live).1
        have nodeU : Node u P es (joinLR P) (2 * HT3.Frames.capacity P) :=
          node_congr (fun p _ => getMem_of_mem query.mem p) h.node
        have agr (k : Nat) (hk : k < F.length) :
            TopCombine.agrees u (TopCombine.slot u k) ↔
              ((fun e : Ent => e.li == Lu[i] && e.ri == Ru[j]) F[k]) = true := by
          rw [h.pre.getElem hk]
          exact agrees_iff hP2 nodeU le_rfl h.small (by omega) (by omega) (by omega)
            query.start h17 h18
        rcases res with ⟨t1, k, run, kb, miss, pc1, cur1, mem1, regs1, x17, x18⟩ |
            ⟨t1, k, l, run, kb, lt, prev, ok, regs1, mem1, pcs⟩
        · have kb' : k ≤ 7 * F.length + 16 := kb
          have fn : F.findIdx? (fun e => e.li == Lu[i] && e.ri == Ru[j]) = none :=
            findIdx_none _ F (fun k hk => Bool.eq_false_iff.mpr
              (fun e => (miss k hk).2 ((agr k hk).mpr e)))
          rw [useB_new fn]
          have h1 := h.keep mem1 regs1
          have fresh := fresh_turn1 c hP hP2 h1 pc1 room (by omega) hi live
            (x17.trans (by congr 1; exact (kid_row hP2 (.inl rfl) h.kl i hi).1))
            (x18.trans (by congr 1; exact (kid_row hP2 (.inr rfl) h.kr j live).1))
            cur1.left cur1.right
          refine (SimRun.steps_then run (sim_bind_flat
            (m₂ := 8 * turns Lu Ru i (j + 1) + hitB P * R0)
            (Q := fun u r cost => UseOut b T P F le re lx ly cx cy Lu Ru t1 u r cost ∧
              cost.blocks + out.length ≤ r.2.length)
            fresh ?_)).conseq (by omega) ?_
          · rintro t2 e c1 ⟨h2, -, -, x29b, x31b, regs2, mem2, pcs, fair1, blk1⟩ -
            have regsL : RegsPreserved loopRegs t1 t2 :=
              fun r hr => regs2 r (fun hm => hr (tip_loop r hm))
            rcases pcs with ⟨pc2, room2⟩ | ⟨pc2, full2⟩
            · have e0 : R0 = HT3.Frames.capacity P - (out ++ [es.length]).length := by
                simp; omega
              rw [e0]
              refine (ih (show turns Lu Ru i (j + 1) ≤ n by omega) h2 pc2 (by simp; omega)
                (by simp; omega) hi (by omega)
                (x29b.trans cur1.left) (x31b.trans cur1.right)).conseq le_rfl ?_
              rintro u r c2 ⟨hl, hb⟩ _
              refine ⟨hl.pre regsL mem2 fair1, ?_⟩
              simp only [ExecCost.add, List.length_append, List.length_singleton] at hb ⊢
              omega
            · have e0 : R0 = 0 := by omega
              rw [e0, List.take_zero, useB_nil]
              refine (SimRun.of_steps_val (es ++ [e], out ++ [es.length]) (.refl t2)).conseq
                (Nat.zero_le _) ?_
              rintro u r c2 ⟨rfl, rfl, rfl⟩ -
              refine ⟨⟨pc2, h2, by simp; omega, regsL, mem2,
                Fair.add fair1 (fair_cost (by omega) (by omega))⟩, ?_⟩
              simp only [ExecCost.add, List.length_append, List.length_singleton]
              omega
          · rintro u r cost ⟨c', ⟨hl, hb⟩, -, rfl⟩ -
            refine ⟨hl.pre (fun r hr => regs1 r (fun hm => hr (clob_loop r hm)))
              (fun p _ => getMem_of_mem mem1 p) (fair_steps run), ?_⟩
            simp only [ExecCost.add] at hb ⊢
            omega
        · have kb' : k ≤ 7 * F.length + 16 := kb
          have lt : l < F.length := lt
          have fs : F.findIdx? (fun e => e.li == Lu[i] && e.ri == Ru[j]) = some l :=
            findIdx_some _ F l lt ((agr l lt).mp ok) (fun k hk => Bool.eq_false_iff.mpr
              (fun e => (prev k hk).2 ((agr k (by omega)).mpr e)))
          rw [useB_reuse fs]
          have mem1' : t1.mem = (TopBatch.put (TopBatch.put t (outAt P + 4 * out.length)
              (ptrP P l)) (0x92000 + 64 * P + 52) (outAt P + 4 * out.length + 4)).mem := by
            rw [mem1]; simp only [TopBatch.Next.Layout.pos, len]; rfl
          have h1 := h.put2 hP hP2 room (l := l) (by omega) mem1' regs1
          have memA : ∀ p, Away P p → t1.getMem p = t.getMem p := fun p hp => by
            rw [getMem_of_mem mem1' p]; exact away_puts hP2 room _ _ hp
          have regsL : RegsPreserved loopRegs t t1 :=
            fun r hr => regs1 r (fun hm => hr (clob_loop r hm))
          rcases pcs with ⟨pc1, room1, x29', x31'⟩ | ⟨pc1, full1⟩
          · rw [len] at room1
            have e0 : R0 = HT3.Frames.capacity P - (out ++ [l]).length := by simp; omega
            rw [e0]
            refine (SimRun.steps_then run (ih (show turns Lu Ru i (j + 1) ≤ n by omega) h1 pc1
              (by simp; exact room1)
              (by simp; omega) hi (by omega) x29' x31')).conseq (by omega) ?_
            rintro u r cost ⟨c', ⟨hl, hb⟩, -, rfl⟩ -
            refine ⟨hl.pre regsL memA (fair_steps run), ?_⟩
            simp only [ExecCost.add, List.length_append, List.length_singleton] at hb ⊢
            omega
          · rw [len] at full1
            have full1 : out.length + 1 = HT3.Frames.capacity P := full1
            have e0 : R0 = 0 := by omega
            rw [e0, List.take_zero, useB_nil]
            refine (SimRun.of_steps_val (es, out ++ [l]) run).conseq (by omega) ?_
            rintro u r cost ⟨rfl, rfl, rfl⟩ -
            exact ⟨⟨pc1, h1, by simp; omega, regsL, memA, fair_steps run⟩, by simp⟩
      · have ag : agree P (atE le Lu[i]) (atE re Ru[j]) = false :=
          Bool.eq_false_iff.mpr (fun e => hit ((label_iff hP hP2 h.kl h.kr i j hi live x29
            x31).mpr e))
        rw [pairs_miss live (by rw [gd]; exact ag)]
        obtain ⟨v, cmp, atNext, regs, mem, -, -, here⟩ :=
          TopBatch.Next.compare_one c.batch pc cur live
        rw [if_pos (bne_iff_ne.mpr hit)] at here
        have ih' := ih (show turns Lu Ru i (j + 1) ≤ n by omega)
          (h.keep mem regs) here room grow hi live atNext.left atNext.right
        rw [hR0, eR] at ih'
        refine (SimRun.steps_then cmp ih').conseq (by omega) ?_
        rintro u r cost ⟨c', ⟨hl, hb⟩, -, rfl⟩ -
        refine ⟨hl.pre (fun r hr => regs r (fun hm => hr (clob_loop r hm)))
          (fun p _ => getMem_of_mem mem p) (fair_steps cmp), ?_⟩
        simp only [ExecCost.add] at hb ⊢
        omega
    · have stop : j = Ru.length := by omega
      subst stop
      obtain ⟨v, regs, mem, res⟩ := TopBatch.Next.end_row c.batch pc cur rfl
      have regsL : RegsPreserved loopRegs t v :=
        fun r hr => regs r (fun hm => hr (clob_loop r hm))
      rcases res with ⟨done, st, here, -⟩ | ⟨more, st, here, cur1⟩
      · have done : i + 1 = Lu.length := done
        have tt1 := (turns_col (Lu := Lu) (Ru := Ru) hi le_rfl).1
        rw [pairs_last le_rfl (by omega), List.take_nil, useB_nil]
        refine (SimRun.of_steps_val (es, out) st).conseq (by omega) ?_
        rintro u r cost ⟨rfl, rfl, rfl⟩ -
        exact ⟨⟨here, h.keep mem regs, grow, regsL, fun p _ => getMem_of_mem mem p,
          fair_steps st⟩, by simp⟩
      · have tr := turns_row (Ru := Ru) more
        rw [pairs_row le_rfl more]
        have ih' := ih (show turns Lu Ru (i + 1) 0 ≤ n by omega)
          (h.keep mem regs) here room grow more (Nat.zero_le _) cur1.left cur1.right
        rw [hR0, eR] at ih'
        refine (SimRun.steps_then st ih').conseq (by omega) ?_
        rintro u r cost ⟨c', ⟨hl, hb⟩, -, rfl⟩ -
        refine ⟨hl.pre regsL (fun p _ => getMem_of_mem mem p) (fair_steps st), ?_⟩
        simp only [ExecCost.add] at hb ⊢
        omega

end Alias29.U2752.Top.Mem
