import SignLogHT3WalkMatchInsert2752

/-!
The matched draw against the control invariant (docs/reduction/HT3FirstPassWalk2752.md,
event 6).

* `JoinOk.transport` : a join other than `j` and its parent keeps `JoinOk` when list `j` and
  `CUR j` change.
* `Inv.of_match` : after `match_insert` on join `j` (with the drawn record received and every
  other join consistent) the walk is at `resume j` with `c j + 1` and `CUR j` the saved cursor.
* `joinCost_suspend` : suspending a draw at partner index `q` costs the draw and credits
  `4 (owed x - q)` partner steps.
* `Inv.resume_match` : at `resume k` with `k/2 ≥ 2`, a matched draw at partner `i` and its
  insertion take one HASH block and at most `89 + 7 c + 4 (i+1)` cycles to `resume (k/2)`, and
  `mu` falls by at least the cycles. `beta` falls by the block.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc label Span Kept)

variable {im : Image} {b : Word} {r s u v : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j k x q : Nat}

theorem child_ne {j' : Nat} (y : Nat) (np : j' ≠ j/2) :
    drawChild j' y ≠ j ∧ otherChild j' y ≠ j := by
  unfold drawChild otherChild; constructor <;> omega

theorem JoinOk.transport {j' : Nat} (h : JoinOk r c st cur j') (ne : j' ≠ j) (np : j' ≠ j/2)
    (n : Nat) (w : Word) :
    JoinOk r (Function.update c j n) st (Function.update cur j w) j' := by
  obtain ⟨d, o⟩ := child_ne (j := j) (st j') np
  refine ⟨?_, fun z => ?_, fun z => ?_⟩
  · rw [Function.update_of_ne o]; exact h.other
  · rw [Function.update_of_ne ne] at z; rw [Function.update_of_ne d]; exact h.drawn z
  · rw [Function.update_of_ne ne] at z ⊢; rw [Function.update_of_ne d]; exact h.suspended z

theorem frame_ne_one {j : Nat} (lo : 2 ≤ j) (hj : j < 824) : frame j ≠ frame 1 := by
  intro e; have := congrArg BitVec.toNat e
  rw [frame_nat (by omega), frame_nat (by decide)] at this; omega

theorem Inv.of_match {p : Point} {w : Word} (inv : Inv b r M p s c st cur)
    (lo : 2 ≤ j) (hj : j < 412) (path : OnPath st j)
    (above : ∀ a, Anc a j → cur a = 0 ∧ (2 ≤ a → c a < cap a))
    (others : ∀ j', 1 ≤ j' → j' < 412 → j' ≠ j → JoinOk r c st cur j')
    (ro : c (otherChild j (st j)) = owed (st j))
    (rc : c (drawChild j (st j)) = st j / 2 + 1)
    (vpc : v.pc = loc b 18) (x4 : v.getReg .x4 = frame j)
    (regs : ∀ i, i ∉ storeScratch → i ∉ TopSeek.scratch → v.getReg i = s.getReg i)
    (hv : Heap r v (Function.update c j (c j + 1)) st (Function.update cur j w))
    (rv : Records v) (hq1 : 1 ≤ q) (hq : q ≤ owed (st j))
    (wN : w.toNat = listStart r (otherChild j (st j)) + 32 * q) :
    Inv b r M (.resume j) v (Function.update c j (c j + 1)) st (Function.update cur j w) := by
  have pj : 1 ≤ j/2 := by omega
  have pAnc : Anc (j/2) j := ⟨1, le_rfl, by simp, pj⟩
  obtain ⟨pcur, _⟩ := above (j/2) pAnc
  have pOk := others (j/2) pj (by omega) (by omega)
  have child : j = drawChild (j/2) (st (j/2)) := by
    have := path 0 (by simp; omega); simpa using this
  have pOther : otherChild (j/2) (st (j/2)) ≠ j := by
    have hc := child; unfold drawChild at hc; unfold otherChild; omega
  have o2 : 2*j ≤ otherChild j (st j) := by unfold otherChild; omega
  have d2 : 2*j ≤ drawChild j (st j) := by unfold drawChild; omega
  have wne : w ≠ 0 := by
    intro e; rw [e] at wN
    have := inv.shape.listLo (otherChild j (st j)) (by omega) (by unfold otherChild; omega)
    simp at wN <;> omega
  refine ⟨inv.shape, hv, fun i hi => ?_, inv.rootReg, inv.ports, ?_, vpc, x4,
    ⟨by simp only [Point.frame]; omega, by simp only [Point.frame]; omega,
      fun _ h => by cases h; exact lo⟩, path, ?_, ?_, ?_, ?_, rv⟩
  · rw [regs i (kept_store hi) (kept_safe hi)]; exact inv.regs i hi
  · rw [regs .x7 (by decide) (by decide)]; exact inv.mode
  · intro a ha
    have ne : a ≠ j := ne_of_lt ha.lt
    obtain ⟨h1, h2⟩ := above a ha
    exact ⟨by rw [Function.update_of_ne ne]; exact h1,
      fun h => by rw [Function.update_of_ne ne]; exact h2 h⟩
  · rw [Function.update_of_ne (by omega)]; exact inv.fresh
  · intro j' j1 j2 hx
    have np : j' ≠ j/2 := hx j rfl
    by_cases e : j' = j
    · subst e
      refine ⟨by rw [Function.update_of_ne (by omega)]; exact ro,
        fun z => absurd (by rw [Function.update_self] at z; exact z) wne,
        fun _ => ⟨by rw [Function.update_of_ne (by omega)]; exact rc,
          q, hq1, hq, by rw [Function.update_self]; exact wN⟩⟩
    · exact (others j' j1 j2 e).transport e np _ _
  · intro k' hk'
    cases hk'
    have cnt := pOk.drawn pcur
    rw [← child] at cnt
    refine ⟨by rw [Function.update_of_ne pOther]; exact pOk.other, child, ?_,
      by rw [Function.update_of_ne (by omega)]; exact pcur⟩
    rw [Function.update_self]; omega

theorem joinCost_suspend (hx : x < stepCap j) {y : Word} (hy : y ≠ 0)
    (hp : pos r j x y = q) :
    joinCost r j x y + stepCost x = joinCost r j x 0 + 4 * (owed x - q) := by
  unfold joinCost
  simp only [if_neg hy, if_true, Nat.add_zero, hp]
  have m := stepSum_mono (Nat.succ_le_of_lt hx)
  unfold stepLeft
  rw [stepSum_succ] at m ⊢
  omega

theorem pos_of {y : Word} (h : y.toNat = listStart r (otherChild j x) + 32 * q) : pos r j x y = q := by
  unfold pos; rw [h]; omega

theorem Inv.resume_match (inv : Inv b r M (.resume k) s c st cur)
    (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code) (hash : Hash)
    (nonroot : 2 ≤ k/2)
    {t0 : MachineState} (run0 : Steps im s 6 6 t0) (keep0 : Kept s t0)
    (at24 : AtRange r t0 (k/2) (st (k/2)) 0)
    {n i : Nat} (run : Steps im t0 n n u) (keep : Kept t0 u) (pc : u.pc = loc b 43)
    (x4 : u.getReg .x4 = t0.getReg .x4) (x14 : u.getReg .x14 = t0.getReg .x14)
    (x20 : u.getReg .x20 = TopSeek.current t0)
    (cur20 : (TopSeek.current t0).toNat = listStart r (drawChild (k/2) (st (k/2))) + 32 * (st (k/2) / 2))
    (hi : i < owed (st (k/2))) (hn : n = 10 + 4 * (i + 1))
    (x16 : (u.getReg .x16).toNat = listStart r (otherChild (k/2) (st (k/2))) + 32 * (0 + i + 1)) :
    ∃ v o, FixedSegment im hash (Eq v) s 1 o ∧ o ≤ 89 + 7 * c (k/2) + 4 * (i + 1) ∧
      Inv b r M (.resume (k/2)) v (Function.update c (k/2) (c (k/2) + 1)) st
        (Function.update cur (k/2) (u.getReg .x16)) ∧
      o + mu r (.resume (k/2)) (Function.update c (k/2) (c (k/2) + 1)) st
        (Function.update cur (k/2) (u.getReg .x16)) < mu r (.resume k) c st cur ∧
      1 + beta (Function.update c (k/2) (c (k/2) + 1)) = beta c := by
  have k2 : 2 ≤ k := inv.range.2.2 k rfl
  have hk : k < 824 := inv.range.2.1
  have rcv := inv.received k rfl
  have kp : Kept s u := keep0.trans keep
  have rc : c (drawChild (k/2) (st (k/2))) = st (k/2) / 2 + 1 := by
    rw [← rcv.child]; exact rcv.count
  have kAnc : Anc (k/2) k := ⟨1, le_rfl, by simp, by omega⟩
  obtain ⟨_, room⟩ := inv.above (k/2) kAnc
  have room := room nonroot
  have hu := inv.heap.congr kp.mem
  have ur (i : Reg) (h : i ∈ kept) : u.getReg i = r.getReg i := by
    rw [kp.regs i (kept_safe h)]; exact inv.regs i h
  have ports : TopHash.Ports u := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := inv.ports
    exact ⟨(ur .x5 (by decide)).trans a1, (ur .x10 (by decide)).trans a2,
      (ur .x11 (by decide)).trans a3, (ur .x12 (by decide)).trans a4,
      (ur .x27 (by decide)).trans a5⟩
  have at43 : MatchAt r u (k/2) (st (k/2)) (i+1) :=
    ⟨by rw [x4, at24.ptr], by rw [x14, at24.side], by rw [x16]; ring_nf, by rw [x20, cur20]⟩
  obtain ⟨v, kk, path, hkk, vpc, x4v, regs, hv, rv⟩ :=
    match_insert seekCode tips twins inv.shape hu (inv.records.of_mem kp.mem) ports
      ((ur .x6 (by decide)).trans inv.rootReg)
      (by rw [kp.regs .x7 (by decide)]; exact inv.mode) pc at43 nonroot (by omega) room
      (by rw [rc]; omega) (by omega) (by rw [rcv.other]; omega) hash
  have o2 : 2 ≤ otherChild (k/2) (st (k/2)) := by unfold otherChild; omega
  have o3 : otherChild (k/2) (st (k/2)) < 824 := by unfold otherChild; omega
  have xlt : st (k/2) < stepCap (k/2) :=
    step_lt_cap (by omega) (by rw [← rcv.other]; exact inv.heap.bound _ o2 o3)
  have wN : (u.getReg .x16).toNat = listStart r (otherChild (k/2) (st (k/2))) + 32 * (i + 1) := by
    rw [x16]; ring_nf
  have inv' := inv.of_match (j := k/2) (v := v) nonroot (by omega) inv.path.parent
    (fun a ha => inv.above a ha.parent)
    (fun j' j1 j2 e => inv.joinOk j' j1 j2 (fun _ h => by cases h; exact e))
    rcv.other rc vpc x4v
    (fun i h1 h2 => by rw [regs i h1 h2, kp.regs i h2]) hv rv (by omega) (by omega) wN
  have wne : u.getReg .x16 ≠ 0 := by
    intro e; rw [e] at wN
    have := inv.shape.listLo _ o2 o3
    simp at wN <;> omega
  refine ⟨v, 6 + (n + (5 + (60 + kk))), .steps run0 (.steps run path), by omega, inv', ?_, ?_⟩
  · have e1 := recLeft_update c nonroot (by omega) room
    have jm : k/2 ∈ joins := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have e2 := sum_update' joins (fun i y => joinCost r i (st i) y) cur jm (u.getReg .x16)
    have js := joinCost_suspend (r := r) xlt wne (pos_of wN)
    have c0 : cur (k/2) = 0 := rcv.fresh
    rw [c0] at e2
    simp only [mu, credit, recCost] at e1 e2 ⊢
    have ow : owed (st (k/2)) ≤ st (k/2) / 2 + 1 := by unfold owed; omega
    unfold stepCost at js
    rw [hn]
    omega
  · have := beta_update c nonroot (by omega) room; omega

#print axioms Inv.of_match
#print axioms Inv.resume_match

end Alias29.U2752.SignerLog.HT3Walk
