import Top2752ScanPartnerB
import Top2752Recovery

/-!
# The lazy reads of a join in recovery mode

Status: proves the queue facts of the batch-mode draw, defines the batch cursor, reads the
partner scan against the queue (`partner_step_b`) and proves both ways into `have` in batch mode
(`live_have_b`, `draw_have_b`); not shown: the machine loop against `moreB`
(`Top2752ScanLoopB`).

Definitions. `CursorB m j X Y s q`: frame `j`'s STEP and CUR words record the model's half-step
`s` and queue `q` over the complete child lists `X`, `Y`: CUR = 0, `q = []` and STEP = `s`; or
STEP = `t` with `s = t + 1`, CUR at slot `c` of the partner list (`c ≤ partners t`, `c` at most
its length) and `q` the queue of draw `t` from partner `c` on.

The children's frames hold `X ++ tX` and `Y ++ tY`, of which COMPLETE marks `X` and `Y`.

Statements (`queue_even_b`, `queue_odd_b`). For a draw `t`, the queue of `newP j X Y t` from
partner `c` on is the scan from `c` to `bound t c nD nO` (the drawing list has `nD` entries, the
partner list `nO`), paired with the drawn entry `t / 2`.

Statements (`live_have_b`, `draw_have_b`), at `join` for frame `P` with x7 = 1:
* CUR at slot `k` of the partner list: `have` in 9 steps with `HaveB _ P t k`.
* CUR = 0 with complete child lengths `nX`, `nY`: at most 20 steps, x4 kept; `full` when
  `nX + nY ≤ t`, otherwise `have` with `HaveB _ P t 0`.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (loc)
set_option autoImplicit false

variable {im : Image} {base : Word} {s : MachineState}

def CursorB (m : MachineState) (j : Nat) (X Y : List Ent) (s : Nat) (q : List (Nat × Nat)) :
    Prop :=
  (curOf m j = 0 ∧ q = [] ∧ stepOf m j = s) ∨
  (∃ t c, s = t + 1 ∧ stepOf m j = t ∧ c ≤ partners t ∧
    c ≤ (if t % 2 = 0 then Y.length else X.length) ∧
    curOf m j = (lists (partnerFrame j t)).toNat + 32 * c ∧
    q = (newP j X Y t).filter fun p => decide (c ≤ partnerIdx t p))

theorem queue_even_b {j t c : Nat} {X Y : List Ent} (ht : t % 2 = 0) :
    (newP j X Y t).filter (fun p => decide (c ≤ partnerIdx t p)) =
      (scanList (fun i => agree j (X.getD (t / 2) default).v (Y.getD i default).v) c
        (bound t c X.length Y.length)).map (fun i => (t / 2, i)) := by
  unfold newP bound
  rw [if_pos ht]
  by_cases hX : t / 2 < X.length
  · rw [List.getElem?_eq_getElem hX, if_pos hX]
    dsimp only
    rw [List.filter_map, show partners t = t / 2 by unfold partners; omega, ← filter_range,
      List.getD_eq_getElem _ _ hX]
    congr 1
    apply List.filter_congr
    intro x _
    simp [partnerIdx, ht]
  · rw [List.getElem?_eq_none (by omega), if_neg hX, scanList_ge le_rfl]
    rfl

theorem queue_odd_b {j t c : Nat} {X Y : List Ent} (ht : t % 2 = 1) :
    (newP j X Y t).filter (fun p => decide (c ≤ partnerIdx t p)) =
      (scanList (fun i => agree j (X.getD i default).v (Y.getD (t / 2) default).v) c
        (bound t c Y.length X.length)).map (fun i => (i, t / 2)) := by
  unfold newP bound
  rw [if_neg (by omega)]
  by_cases hY : t / 2 < Y.length
  · rw [List.getElem?_eq_getElem hY, if_pos hY]
    dsimp only
    rw [List.filter_map, show partners t = t / 2 + 1 by unfold partners; omega, ← filter_range,
      List.getD_eq_getElem _ _ hY]
    congr 1
    apply List.filter_congr
    intro x _
    simp [partnerIdx, ht]
  · rw [List.getElem?_eq_none (by omega), if_neg hY, scanList_ge le_rfl]
    rfl

/-- `scan_run_b` read against two complete children: the run follows the queue
`(newP P X Y t).filter (k ≤ partnerIdx t ·)`. It reaches seek exactly when the queue is empty, and
otherwise reaches `matched` with x17, x18 the slots of its head `p` and CUR past `p`; the rest of
the queue is the filter from `partnerIdx t p + 1`. -/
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

theorem partner_step_b (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 24) {P t k : Nat}
    (hP : 1 ≤ P) (hP2 : P < 412) (h : HaveB s P t k) {X Y tX tY : List Ent}
    {lX lY : Nat → Ent → Nat × Nat} {cX cY : Nat}
    (nX : Node s (2 * P) (X ++ tX) lX cX) (nY : Node s (2 * P + 1) (Y ++ tY) lY cY)
    (fX : compOf s (2 * P) = (lists (2 * P)).toNat + 32 * X.length)
    (fY : compOf s (2 * P + 1) = (lists (2 * P + 1)).toNat + 32 * Y.length)
    (capX : cX ≤ HT3.Frames.capacity (2 * P)) (capY : cY ≤ HT3.Frames.capacity (2 * P + 1))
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
          q' = (newP P X Y t).filter (fun p' => decide (partnerIdx t p + 1 ≤ partnerIdx t p'))) := by
  have bX := nX.bound; have bY := nY.bound
  simp only [List.length_append] at bX bY
  exact partner_step_w c pc hP hP2 h nX nY fX fY (by omega) (by omega) ht hk hk'

/-! ### Into `have` in batch mode -/

private theorem pairs' : ∀ P, P < 412 → addr (2 * P) ^^^ 64 = addr (2 * P + 1) ∧
    addr (2 * P + 1) ^^^ 64 = addr (2 * P) ∧ addr (2 * P) + 64 = addr (2 * P + 1) := by
  decide +kernel

private theorem lists_big' : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

private theorem ofNat_toNat'' (x : Word) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

private theorem frame0'' (j : Nat) : frameAt j 0 = addr j := by
  simp [frameAt]

/-- The words a join reads at `join`, through `Static`. -/
theorem field_frames {P : Nat} (hP2 : P < 412) (p4 : s.getReg .x4 = addr P) (st : Static s P) :
    TopSeek.draw s = addr (2 * P + stepOf s P % 2) ∧
    TopSeek.other s = addr (partnerFrame P (stepOf s P)) ∧
    TopSeek.field s 24 = BitVec.ofNat 64 (stepOf s P) ∧
    TopSeek.side (TopSeek.field s 24) = BitVec.ofNat 64 (stepOf s P % 2) ∧
    TopSeek.field s 28 = BitVec.ofNat 64 (curOf s P) := by
  obtain ⟨-, -, E3⟩ := pairs' P hP2
  have f16 : TopSeek.field s 16 = addr (2 * P) := by
    have := field_half p4 4 (by decide)
    rw [show 4 * 4 = 16 from rfl] at this
    rw [this]
    show BitVec.ofNat 64 (half s (frameAt P 16) 0) = _
    rw [st.left, if_pos hP2, ofNat_toNat'']
  have f24 : TopSeek.field s 24 = BitVec.ofNat 64 (stepOf s P) := field_half p4 6 (by decide)
  have sd := side_ofNat (stepOf s P) (half_lt _ _ _)
  refine ⟨?_, ?_, f24, by rw [f24, sd], field_half p4 7 (by decide)⟩
  · rw [TopSeek.draw, f16, f24, TopSeek.offset, sd]
    rcases Nat.mod_two_eq_zero_or_one (stepOf s P) with e | e
    · rw [e, Nat.add_zero, show (BitVec.ofNat 64 0 <<< (6 : Nat) : Word) = 0 by decide, add_zero]
    · rw [e]; exact E3
  · rw [TopSeek.other, f16, f24, TopSeek.offset, sd]
    rcases Nat.mod_two_eq_zero_or_one (stepOf s P) with e | e
    · rw [e, partnerFrame, if_pos e]; exact E3
    · rw [e, partnerFrame, if_neg (by omega),
        show (BitVec.ofNat 64 1 <<< (6 : Nat) ^^^ 64 : Word) = 0 by decide, add_zero]

/-- A saved cursor in batch mode goes to `have` with `HaveB`. -/
theorem live_have_b (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 6) {P k : Nat}
    (hP : 1 ≤ P) (hP2 : P < 412) (p4 : s.getReg .x4 = addr P) (mode : s.getReg .x7 = 1)
    (st : Static s P)
    (cur : curOf s P = (lists (partnerFrame P (stepOf s P))).toNat + 32 * k) :
    ∃ u, Steps im s 9 9 u ∧ u.pc = loc base 24 ∧ TopSeek.Kept s u ∧ HaveB u P (stepOf s P) k := by
  obtain ⟨dr, ot, f24, sd, f28⟩ := field_frames hP2 p4 st
  have big := (lists_big' (partnerFrame P (stepOf s P)) (by rw [partnerFrame]; split <;> omega)).1
  obtain ⟨u, run, upc, ch⟩ := join_live c pc (by omega) p4 (by omega)
  have lv : TopSeek.live s = true := by
    rw [TopSeek.live, f28, cur]
    apply bne_iff_ne.mpr
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := half_lt s (frameAt P 24) 1; unfold curOf at cur; omega)] at this
    simp at this
    omega
  have fr := ch.frame
  simp only [lv, Bool.true_or, if_true] at fr
  exact ⟨u, run, upc, ch.toKept, fr.trans p4, ch.drawn.trans dr, ch.partner.trans ot,
    by rw [ch.step, f24], by rw [ch.bit, sd], by rw [ch.cursor, f28, cur]; rfl,
    (ch.regs .x7 (by decide)).trans mode⟩

/-- A fresh draw in batch mode: past the children's complete lengths it goes to `full`, otherwise
to `have` with `HaveB` from partner 0. -/
theorem draw_have_b (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 6) {P nX nY : Nat}
    (hP : 1 ≤ P) (hP2 : P < 412) (p4 : s.getReg .x4 = addr P) (mode : s.getReg .x7 = 1)
    (st : Static s P) (cur : curOf s P = 0)
    (sX : startOf s (2 * P) = (lists (2 * P)).toNat)
    (sY : startOf s (2 * P + 1) = (lists (2 * P + 1)).toNat)
    (fX : compOf s (2 * P) = (lists (2 * P)).toNat + 32 * nX)
    (fY : compOf s (2 * P + 1) = (lists (2 * P + 1)).toNat + 32 * nY)
    (cX : nX ≤ HT3.Frames.capacity (2 * P)) (cY : nY ≤ HT3.Frames.capacity (2 * P + 1)) :
    ∃ u n, Steps im s n n u ∧ n ≤ 20 ∧ TopSeek.Kept s u ∧ u.getReg .x4 = addr P ∧
      (nX + nY ≤ stepOf s P → u.pc = loc base 159) ∧
      (stepOf s P < nX + nY → u.pc = loc base 24 ∧ HaveB u P (stepOf s P) 0) := by
  obtain ⟨dr, ot, f24, sd, f28⟩ := field_frames hP2 p4 st
  obtain ⟨X1, X2⟩ := lists_big' (2 * P) (by omega)
  obtain ⟨Y1, Y2⟩ := lists_big' (2 * P + 1) (by omega)
  have lv : TopSeek.live s = false := by rw [TopSeek.live, f28, cur]; rfl
  have bt : TopSeek.batch s = true := by rw [TopSeek.batch, mode]; rfl
  obtain ⟨a, run1, apc, ch⟩ := TopSeek.join c pc (by rw [p4]; exact span_frame (by omega))
  simp only [TopSeek.joinCost, TopSeek.joinPC, lv, bt, Bool.false_eq_true, ↓reduceIte] at run1 apc
  have fr := ch.frame
  simp only [lv, bt, Bool.or_true, ↓reduceIte] at fr
  have memA (p : Word) : a.getMem p = s.getMem p := by
    unfold MachineState.getMem; rw [ch.mem]
  set t := stepOf s P with ht
  set D := 2 * P + t % 2 with hD
  set O := partnerFrame P t with hO
  have a9 : a.getReg .x9 = addr D := ch.drawn.trans dr
  have a8 : a.getReg .x8 = addr O := ch.partner.trans ot
  have tl : t < 2^32 := half_lt _ _ _
  -- the two lists as drawing and partner child
  have sides : ((startOf s D = (lists D).toNat ∧ compOf s D = (lists D).toNat + 32 * nX ∧
      startOf s O = (lists O).toNat ∧ compOf s O = (lists O).toNat + 32 * nY) ∨
      (startOf s D = (lists D).toNat ∧ compOf s D = (lists D).toNat + 32 * nY ∧
      startOf s O = (lists O).toNat ∧ compOf s O = (lists O).toNat + 32 * nX)) ∧
      0xc0000 ≤ (lists D).toNat ∧ (lists D).toNat + 32 * nX + 32 * nY ≤ 2^25 ∧
      0xc0000 ≤ (lists O).toNat ∧ (lists O).toNat + 32 * nX + 32 * nY ≤ 2^25 := by
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · have eD : D = 2 * P := by omega
      have eO : O = 2 * P + 1 := by rw [hO, partnerFrame, if_pos e]
      rw [eD, eO]
      exact ⟨.inl ⟨sX, fX, sY, fY⟩, X1, by omega, Y1, by omega⟩
    · have eD : D = 2 * P + 1 := by omega
      have eO : O = 2 * P := by rw [hO, partnerFrame, if_neg (by omega)]
      rw [eD, eO]
      exact ⟨.inr ⟨sY, fY, sX, fX⟩, Y1, by omega, X1, by omega⟩
  obtain ⟨sd2, D1, D2, O1, O2⟩ := sides
  have startN (j : Nat) (r : Reg) (h : a.getReg r = addr j) :
      (TopSeek.startAt a r).toNat = startOf s j := by
    rw [TopSeek.startAt, first_half, h, BitVec.toNat_ofNat, ← frame0'', half, memA, ← half,
      ← startOf]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (half_lt s (frameAt j 0) 0) (by decide))
  have compN (j : Nat) (r : Reg) (h : a.getReg r = addr j) :
      (TopSeek.complete a r).toNat = compOf s j := by
    rw [complete_half a h, BitVec.toNat_ofNat, compOf, half, memA, ← half, ← compOf]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (half_lt s (frameAt j 40) 1) (by decide))
  have totalN : (TopSeek.total a).toNat = nX + nY := by
    rw [TopSeek.total, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_sub, compN _ _ a8, startN _ _ a8, compN _ _ a9, startN _ _ a9,
      Nat.shiftRight_eq_div_pow]
    rcases sd2 with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ <;> rw [e1, e2, e3, e4] <;> omega
  have stepA : a.getReg .x13 = BitVec.ofNat 64 t := ch.step.trans f24
  have doneE : TopSeek.done a = decide (nX + nY ≤ t) := by
    rw [TopSeek.done, stepA, BitVec.ult, totalN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases e : nX + nY ≤ t
    · rw [decide_eq_true e, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false e, decide_eq_true (by omega)]; rfl
  have hOl : O < 824 := by rw [hO, partnerFrame]; split <;> omega
  have spO : TopSeek.Span (a.getReg .x8) 64 := by rw [a8]; exact span_frame hOl
  have spD : TopSeek.Span (a.getReg .x9) 64 := by rw [a9]; exact span_frame (by omega)
  obtain ⟨u, run2, upc, row, u16, -⟩ := TopSeek.batch_draw c apc spO spD
  have u4 : u.getReg .x4 = addr P := row.frame.trans (fr.trans p4)
  have keep : TopSeek.Kept s u := ch.toKept.trans row.toKept
  by_cases dn : nX + nY ≤ t
  · simp only [doneE, decide_eq_true_eq, dn, ↓reduceIte] at run2 upc
    exact ⟨u, 10 + 9, run1.trans run2, by omega, keep, u4, fun _ => upc, fun h => absurd h (by omega)⟩
  · simp only [doneE, decide_eq_true_eq, dn, ↓reduceIte] at run2 upc
    refine ⟨u, 10 + 10, run1.trans run2, by omega, keep, u4, fun h => absurd h dn,
      fun _ => ⟨upc, u4, row.draw.trans a9, row.other.trans a8, row.step.trans stepA,
        by rw [row.side, ch.bit, sd], ?_,
        (row.regs .x7 (by decide)).trans ((ch.regs .x7 (by decide)).trans mode)⟩⟩
    rw [← hO]
    apply BitVec.eq_of_toNat_eq
    rw [u16, startN _ _ a8, slotAt, BitVec.toNat_ofNat]
    rcases sd2 with ⟨-, -, e3, -⟩ | ⟨-, -, e3, -⟩ <;> rw [e3] <;> omega

#print axioms live_have_b
#print axioms draw_have_b

#print axioms partner_step_b

#print axioms queue_even_b
#print axioms queue_odd_b

end Alias29.U2752.Top.Mem
