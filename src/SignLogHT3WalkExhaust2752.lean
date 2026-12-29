import SignLogHT3WalkDrawAt2752

/-!
The resume entry and the exhausted draw of the HT3 first pass
(docs/reduction/HT3FirstPassWalk2752.md, events 4 and 5).

* `sibling_frame`, `cap_sibling` : the partner frame is the XOR-64 sibling; siblings have equal
  capacity.
* `Inv.resume_range` : at `resume k` six steps reach `loc 24` on the parent `j = k/2` with
  `AtRange r t j (st j) 0`.
* `Records.of_agree` : the record invariant reads only frame headers and list memory.
* `Inv.advance` : from an exhausted draw at `loc 51` on a join `j` whose draw is the one
  `Received` (or live) describes, the advance reaches `seek j` with `STEP j + 1` and `CUR j = 0`.
* `advance_counts` : after the exhausted draw `x` the join demands draw `x+1`.
* `Inv.resume_exhaust` : given the resume run and an exhausted draw on `k/2`
  (`11 + 4 owed (st (k/2))` steps), the advance reaches `seek (k/2)` with `STEP + 1`, and `mu`
  falls by at least all the steps.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc label Span Kept)

variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j k x : Nat}

theorem sibling_table : ∀ a : Fin 412,
    frame (2*a.val) ^^^ 64 = frame (2*a.val+1) ∧ frame (2*a.val+1) ^^^ 64 = frame (2*a.val) := by
  decide +kernel

theorem sibling_frame (hj : j < 412) (y : Nat) :
    frame (drawChild j y) ^^^ 64 = frame (otherChild j y) := by
  have t := sibling_table ⟨j, hj⟩
  simp only at t
  unfold drawChild otherChild
  rcases Nat.mod_two_eq_zero_or_one y with h | h <;> rw [h]
  · simpa using t.1
  · simpa using t.2

theorem cap_sibling_table : ∀ a : Fin 412, cap (2*a.val+1) = cap (2*a.val) := by
  decide +kernel

theorem cap_sibling (hj : j < 412) : cap (2*j+1) = cap (2*j) := cap_sibling_table ⟨j, hj⟩

theorem cap_small (j : Nat) : cap j ≤ 7183 := by
  unfold cap; split_ifs <;> omega

/-- `STEP` stays below its cap while the partner list holds `owed STEP` records. -/
theorem step_lt_cap (hj : j < 412) (h : owed x ≤ cap (otherChild j x)) : x < stepCap j := by
  have e : cap (otherChild j x) = cap (2*j) := by
    unfold otherChild
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> rw [h2]
    · exact cap_sibling hj
    · simp
  rw [e] at h; unfold stepCap; unfold owed at h; omega

theorem OnPath.parent (h : OnPath st k) : OnPath st (k/2) := by
  intro i hi
  have e1 : k / 2^(i+1+1) = k/2/2^(i+1) := div_pow_succ k (i+1)
  have e2 : k / 2^(i+1) = k/2/2^i := div_pow_succ k i
  have := h (i+1) (by rw [e1]; exact hi)
  rw [e1, e2] at this; exact this

theorem OnPath.update (h : OnPath st k) (v : Nat) : OnPath (Function.update st k v) k := by
  intro i hi
  have le := Nat.div_le_self k (2^(i+1))
  have lt : k / 2^(i+1) < k := Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))
  rw [Function.update_of_ne (by omega)]
  exact h i hi

theorem Anc.parent {a : Nat} (h : Anc a (k/2)) : Anc a k := by
  obtain ⟨i, hi, eq, ha⟩ := h
  exact ⟨i+1, by omega, by rw [div_pow_succ]; exact eq, ha⟩

theorem Anc.lt {a : Nat} (h : Anc a k) : a < k := by
  obtain ⟨i, hi, rfl, ha⟩ := h
  have le := Nat.div_le_self k (2^i)
  exact Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))

theorem Records.of_agree (rec : Records s) (shape : Shape r M) (heap : Heap r s c st cur)
    (agree : ∀ q, (0x9ee00 ≤ q.toNat ∨ ∃ k, k < 824 ∧ q = frame k) → t.getMem q = s.getMem q) :
    Records t := by
  have fr (k : Nat) (hk : k < 824) : t.getMem (frame k) = s.getMem (frame k) :=
    agree _ (.inr ⟨k, hk, rfl⟩)
  have ls (k : Nat) (hk : k < 824) : listStart t k = listStart s k := by
    unfold listStart; rw [fr k hk]
  have le (k : Nat) (hk : k < 824) : listEnd t k = listEnd s k := by
    unfold listEnd; rw [fr k hk]
  have il (k : Nat) (hk : k < 824) (p : Word) : InList t k p ↔ InList s k p := by
    unfold InList; rw [ls k hk, le k hk]
  intro j j1 j2 p hp bb hb
  have hp' := (il j (by omega) p).1 hp
  obtain ⟨i, eq, room⟩ := hp'
  have llo := shape.listLo j j1 (by omega)
  have st0 := heap.start j (by omega) (by omega)
  have fin := heap.finish j j1 (by omega)
  have bnd := heap.bound j j1 (by omega)
  have ltop := shape.listTop j j1 (by omega)
  have p16 : t.getMem (p+16) = s.getMem (p+16) := by
    apply agree; left
    rw [BitVec.toNat_add, show (16 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [p16]
  exact (il _ (by omega) _).2 (rec j j1 j2 p ⟨i, eq, room⟩ bb hb)

/-- The frame header and the STEP word sit on different doublewords; list memory is above the
frame area. -/
theorem agree_write (hj : j < 824) {q : Word}
    (h : 0x9ee00 ≤ q.toNat ∨ ∃ k, k < 824 ∧ q = frame k) : q ≠ frame j + BitVec.ofNat 64 24 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [frame_add_nat hj 24 (by decide)] at this
  rcases h with h | ⟨k, hk, rfl⟩
  · omega
  · rw [frame_nat (by omega)] at this; omega

theorem Inv.resume_range (inv : Inv b r M (.resume k) s c st cur)
    (code : CodeAt im b TopSeek.code) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = loc b 24 ∧ Kept s t ∧
      AtRange r t (k/2) (st (k/2)) 0 := by
  have hk : k < 824 := inv.range.2.1
  have k2 : 2 ≤ k := inv.range.2.2 k rfl
  have rcv := inv.received k rfl
  have ptr : s.getReg .x4 = frame k := inv.ptr
  have par : TopSeek.field s 20 = frame (k/2) := by
    have pr := inv.shape.parent k k2 hk
    rw [TopSeek.field, ptr, word_hi s _ 20 16 rfl rfl]
    rw [hi32] at pr ⊢
    rw [inv.heap.static inv.shape (by omega) hk 16 (by decide) (by decide) (by decide) (by decide)]
    exact pr
  have sib : s.getReg .x4 ^^^ 64 = frame (otherChild (k/2) (st (k/2))) := by
    rw [ptr]
    conv => lhs; rw [rcv.child]
    exact sibling_frame (by omega) _
  obtain ⟨t, run, tpc, keep, x4, x9, x8, x13, x14, x16⟩ :=
    TopSeek.resume code inv.pc (by rw [ptr]; exact frame_span hk)
      (by rw [par]; exact frame_span (by omega)) (by rw [sib]; exact frame_span (by unfold otherChild; omega))
  have step := inv.heap.step (k/2) (by omega) (by omega)
  have o2 : 2 ≤ otherChild (k/2) (st (k/2)) := by unfold otherChild; omega
  have o3 : otherChild (k/2) (st (k/2)) < 824 := by unfold otherChild; omega
  refine ⟨t, run, tpc, keep, ⟨by rw [x4, par], by rw [x9, ptr, ← rcv.child], by rw [x8, sib],
    by rw [x13, par, step], ?_, ?_⟩⟩
  · rw [x14, par, step, TopSeek.side, BitVec.toNat_and, BitVec.toNat_ofNat]
    have : (1 : Word).toNat = 1 := rfl
    rw [this, Nat.and_one_is_mod]
    have small : st (k/2) < 2^64 := by
      have := rcv.other
      have b := inv.heap.bound _ o2 o3
      have := cap_small (otherChild (k/2) (st (k/2)))
      unfold owed at *; omega
    rw [Nat.mod_eq_of_lt small]
  · rw [x16, sib, TopSeek.first, toNat_zext32, ← inv.heap.start _ (by omega) o3]
    simp; rfl

/-- The exhausted draw on `j` followed by the advance. `before` is the state at `resume` or at
the live seek; its invariant gives every join but `j`. -/
theorem Inv.advance {p : Point} (inv : Inv b r M p s c st cur) (code : CodeAt im b TopSeek.code)
    {u : MachineState} (lo : 1 ≤ j) (hj : j < 412) (pc : u.pc = loc b 51)
    (keep : Kept s u) (x4 : u.getReg .x4 = frame j) (x13 : u.getReg .x13 = BitVec.ofNat 64 (st j))
    (small : st j + 1 < 2^32) :
    ∃ t, Steps im u 4 4 t ∧ t.pc = b ∧ t.getReg .x4 = frame j ∧
      (∀ i ∈ kept, t.getReg i = s.getReg i) ∧ t.getReg .x7 = s.getReg .x7 ∧
      Heap r t c (Function.update st j (st j + 1)) (Function.update cur j 0) ∧ Records t := by
  have hu : Heap r u c st cur := inv.heap.congr keep.mem
  obtain ⟨t, run, tpc, w, _⟩ := TopSeek.advance code pc (by rw [x4]; exact frame_span (by omega))
  have ht := hu.after_advance x4 lo hj x13 small w
  have sa := stateAddr_frame (s := u) x4
  refine ⟨t, run, tpc, by rw [w.frame, x4], fun i hi => ?_, ?_, ht, ?_⟩
  · rw [w.regs i (kept_safe hi), keep.regs i (kept_safe hi)]
  · rw [w.regs .x7 (by decide), keep.regs .x7 (by decide)]
  · apply Records.of_agree (inv.records.of_mem keep.mem) inv.shape hu
    intro q hq
    exact w.keep q (by rw [sa]; exact agree_write (by omega) hq)

theorem joinCost_advance (hj : j < 412) (hx : x < stepCap j) :
    joinCost r j (x+1) 0 + stepCost x + 220 = joinCost r j x 0 := by
  unfold joinCost
  simp only [if_true, Nat.add_zero]
  have m := stepSum_mono (Nat.succ_le_of_lt hx)
  unfold stepLeft
  rw [stepSum_succ] at m ⊢
  omega

/-- After the exhausted draw `x` the join demands draw `x+1`. -/
theorem advance_counts (ro : c (otherChild j x) = owed x) (rc : c (drawChild j x) = x / 2 + 1) :
    c (otherChild j (x+1)) = owed (x+1) ∧ c (drawChild j (x+1)) = (x+1) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have e1 : otherChild j x = 2*j+1 := by unfold otherChild; omega
    have e2 : drawChild j x = 2*j := by unfold drawChild; omega
    have e3 : otherChild j (x+1) = 2*j := by unfold otherChild; omega
    have e4 : drawChild j (x+1) = 2*j+1 := by unfold drawChild; omega
    rw [e1] at ro; rw [e2] at rc; rw [e3, e4]
    unfold owed at *; omega
  · have e1 : otherChild j x = 2*j := by unfold otherChild; omega
    have e2 : drawChild j x = 2*j+1 := by unfold drawChild; omega
    have e3 : otherChild j (x+1) = 2*j+1 := by unfold otherChild; omega
    have e4 : drawChild j (x+1) = 2*j := by unfold drawChild; omega
    rw [e1] at ro; rw [e2] at rc; rw [e3, e4]
    unfold owed at *; omega

theorem Inv.resume_exhaust (inv : Inv b r M (.resume k) s c st cur)
    (code : CodeAt im b TopSeek.code) {u : MachineState} {n : Nat}
    (t0 : MachineState) (run0 : Steps im s 6 6 t0) (keep0 : Kept s t0)
    (run : Steps im t0 n n u) (keep : Kept t0 u) (pc : u.pc = loc b 51)
    (x4 : u.getReg .x4 = t0.getReg .x4) (x13 : u.getReg .x13 = t0.getReg .x13)
    (at24 : AtRange r t0 (k/2) (st (k/2)) 0) (hn : n = 11 + 4 * owed (st (k/2))) :
    ∃ v o, Steps im s o o v ∧
      Inv b r M (.seek (k/2)) v c (Function.update st (k/2) (st (k/2) + 1)) cur ∧
      o + mu r (.seek (k/2)) c (Function.update st (k/2) (st (k/2) + 1)) cur ≤
        mu r (.resume k) c st cur := by
  have k2 : 2 ≤ k := inv.range.2.2 k rfl
  have hk : k < 824 := inv.range.2.1
  have rcv := inv.received k rfl
  have o2 : 2 ≤ otherChild (k/2) (st (k/2)) := by unfold otherChild; omega
  have o3 : otherChild (k/2) (st (k/2)) < 824 := by unfold otherChild; omega
  have ocap := inv.heap.bound _ o2 o3
  have xlt : st (k/2) < stepCap (k/2) :=
    step_lt_cap (by omega) (by rw [← rcv.other]; exact ocap)
  have sc : stepCap (k/2) ≤ 2*7183+1 := by have := cap_small (2*(k/2)); unfold stepCap; omega
  have small : st (k/2) + 1 < 2^32 := by omega
  have kp : Kept s u := keep0.trans keep
  obtain ⟨v, run2, vpc, x4v, regs, x7v, hv, recv⟩ :=
    inv.advance code (j := k/2) (by omega) (by omega) pc kp (by rw [x4, at24.ptr])
      (by rw [x13, at24.step]) small
  have curj : cur (k/2) = 0 := rcv.fresh
  have hv' : Heap r v c (Function.update st (k/2) (st (k/2) + 1)) cur := by
    have e : Function.update cur (k/2) 0 = cur := by
      rw [← curj]; exact Function.update_eq_self _ _
    rwa [e] at hv
  refine ⟨v, 6 + n + 4, (run0.trans run).trans run2, ⟨inv.shape, hv', ?_, inv.rootReg, inv.ports,
    ?_, vpc, x4v, ⟨by simp only [Point.frame]; omega, by simp only [Point.frame]; omega,
    (fun _ h => by cases h)⟩, ?_, ?_, ?_, ?_, (fun _ h => by cases h), recv⟩, ?_⟩
  · intro i hi; rw [regs i hi]; exact inv.regs i hi
  · rw [x7v]; exact inv.mode
  · exact (inv.path.parent).update _
  · intro a ha
    exact inv.above a ha.parent
  · by_cases h1 : k/2 = 1
    · rw [← h1]; exact curj
    · exact inv.fresh
  · intro j' j1 j2 _
    by_cases e : j' = k/2
    · subst e
      have rc : c (drawChild (k/2) (st (k/2))) = st (k/2) / 2 + 1 := by
        rw [← rcv.child]; exact rcv.count
      obtain ⟨a1, a2⟩ := advance_counts rcv.other rc
      refine ⟨by rw [Function.update_self]; exact a1, fun _ => by rw [Function.update_self]; exact a2,
        fun h => absurd curj h⟩
    · have h := inv.joinOk j' j1 j2 (fun _ hk' => by cases hk'; exact e)
      have hs : Function.update st (k/2) (st (k/2) + 1) j' = st j' := Function.update_of_ne e _ _
      exact ⟨by rw [hs]; exact h.other, fun z => by rw [hs]; exact h.drawn z,
        fun z => by rw [hs]; exact h.suspended z⟩
  · -- the measure
    have jm : k/2 ∈ joins := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have e := sum_update joins (fun i z => joinCost r i z (cur i)) st jm (st (k/2) + 1)
    have ja := joinCost_advance (r := r) (by omega) xlt
    have cr := seekCredit_le (k/2)
    rw [curj] at e
    simp only [mu, credit] at e ⊢
    rw [hn]
    have ow : owed (st (k/2)) ≤ st (k/2) / 2 + 1 := by unfold owed; omega
    unfold stepCost at ja
    omega

#print axioms sibling_frame
#print axioms Records.of_agree
#print axioms Inv.resume_range
#print axioms Inv.advance
#print axioms Inv.resume_exhaust

end Alias29.U2752.SignerLog.HT3Walk
