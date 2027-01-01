import SignLogHT3WalkRun2752

/-!
The HT3 first pass with its residual measure (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"One measure for both passes"). `Inv.run` forgets the measure left at the exit; here the exit
hands its residual to a continuation, so the second pass is priced against the same potential.

* `ExitR b r M t e bb` : `t` is one of the two exits of `Exit`, reached by `n` cycles from a
  control point `(p, s, c, st, cur)` with `Inv`, where `mu ≤ e + n` and `bb = beta c`.
* `Inv.run_cont` : if every exit `t` with residuals `e, bb` continues to `post` within
  `B + bb` blocks and `K + e` cycles, then from `Inv` the walk reaches `post` within
  `beta c + B` blocks and `K + mu` cycles.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc label Span Kept word)

variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {k : Nat}

/-- An exit with residual measure `e` and residual block count `bb`. -/
def ExitR (b : Word) (r : MachineState) (M : Nat → Nat) (t : MachineState) (e bb : Nat) : Prop :=
  ∃ (p : Point) (s : MachineState) (c st : Nat → Nat) (cur : Nat → Word) (n : Nat),
    Inv b r M p s c st cur ∧ bb = beta c ∧ mu r p c st cur ≤ e + n ∧
    ((∃ k, p = .seek k ∧ 2 ≤ k ∧ c k = cap k ∧ Kept s t ∧ t.pc = loc b 159 ∧
        t.getReg .x4 = frame k ∧ n = 4) ∨
      (∃ k i, p = .resume k ∧ k / 2 = 1 ∧ Kept s t ∧ t.pc = loc b 43 ∧
        MatchAt r t 1 (st 1) (i+1) ∧ i < owed (st 1) ∧ t.getReg .x13 = BitVec.ofNat 64 (st 1) ∧
        n = 16 + 4 * (i + 1)))

theorem Inv.seek_full_data (inv : Inv b r M (.seek k) s c st cur) (code : CodeAt im b TopSeek.code)
    (lo : 2 ≤ k) (full : c k = cap k) :
    ∃ t, Steps im s 4 4 t ∧ Kept s t ∧ t.pc = loc b 159 ∧ t.getReg .x4 = frame k := by
  have hk : k < 824 := inv.range.2.1
  have ptr : s.getReg .x4 = frame k := inv.ptr
  have x6 : s.getReg .x6 = frame 1 := (inv.regs .x6 (by decide)).trans inv.rootReg
  have rootF : TopSeek.root s = false := by
    rw [TopSeek.root, ptr, x6]; simpa using frame_ne_one lo hk
  have endN : (word s (frame k) 4).toNat = listStart r k + 32 * c k := by
    rw [word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32,
      ← inv.heap.finish k lo hk]; rfl
  have limN : (word s (frame k) 8).toNat = listStart r k + 32 * cap k := by
    rw [word_lo s _ 8 rfl rfl, lo32,
      inv.heap.static inv.shape (by omega) hk 8 (by decide) (by decide) (by decide) (by decide)]
    exact inv.shape.limit k lo hk
  have fullT : TopSeek.full s = true := by
    unfold TopSeek.full TopSeek.field; rw [ptr]
    simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [endN, limN, full]; omega
  obtain ⟨t, run, tpc, x4, keep⟩ := TopSeek.seek code inv.pc (ptr.symm ▸ frame_span hk)
  simp only [TopSeek.seekPC, TopSeek.seekCost, rootF, fullT, Bool.false_eq_true, if_false,
    if_true] at run tpc
  exact ⟨t, run, keep, tpc, by rw [x4, ptr]⟩

theorem Inv.run_cont (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code) (hash : Hash)
    (post : MachineState → Prop) (K B : Nat)
    (cont : ∀ t e bb, ExitR b r M t e bb → FixedSegment im hash post t (B + bb) (K + e)) :
    ∀ n (p : Point) (s : MachineState) (c st : Nat → Nat) (cur : Nat → Word),
      mu r p c st cur ≤ n → Inv b r M p s c st cur →
      FixedSegment im hash post s (beta c + B) (K + mu r p c st cur) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p s c st cur hmu inv
  have next : ∀ (p' : Point) (s' : MachineState) (c' st' : Nat → Nat) (cur' : Nat → Word),
      mu r p' c' st' cur' < mu r p c st cur → Inv b r M p' s' c' st' cur' →
      FixedSegment im hash post s' (beta c' + B) (K + mu r p' c' st' cur') :=
    fun p' s' c' st' cur' h inv' => ih _ (lt_of_lt_of_le h hmu) p' s' c' st' cur' le_rfl inv'
  cases p with
  | seek k =>
    have hk : k < 824 := inv.range.2.1
    have k1 : 1 ≤ k := inv.range.1
    have cr : 50 ≤ mu r (.seek k) c st cur := by
      have : 50 ≤ seekCredit k := by unfold seekCredit; omega
      simp only [mu, credit]; omega
    by_cases root : k = 1
    · subst root
      obtain ⟨t, n', run, hn', inv', hmu'⟩ :=
        inv.descend seekCode le_rfl (by decide) inv.fresh (fun h => absurd h (by decide))
      exact (FixedSegment.steps run (next _ t c st cur (by omega) inv')).weaken le_rfl (by omega)
    have k2 : 2 ≤ k := by omega
    have bnd := inv.heap.bound k k2 hk
    by_cases full : c k = cap k
    · obtain ⟨t, run, keep, tpc, x4⟩ := inv.seek_full_data seekCode k2 full
      have ex : ExitR b r M t (mu r (.seek k) c st cur - 4) (beta c) :=
        ⟨.seek k, s, c, st, cur, 4, inv, rfl, by omega, .inl ⟨k, rfl, k2, full, keep, tpc, x4, rfl⟩⟩
      exact (FixedSegment.steps run (cont t _ _ ex)).weaken (by omega) (by omega)
    have room : c k < cap k := by omega
    by_cases tip : 412 ≤ k
    · obtain ⟨v, o, seg, ho, inv', hmu', hbeta⟩ := inv.tip seekCode tips twins tip hk room hash
      have tail := next _ v _ st cur (by omega) inv'
      exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)
    have hj : k < 412 := by omega
    by_cases dem : cur k = 0
    · obtain ⟨t, n', run, hn', inv', hmu'⟩ :=
        inv.descend seekCode k1 hj dem (fun _ => room)
      exact (FixedSegment.steps run (next _ t c st cur (by omega) inv')).weaken le_rfl (by omega)
    · obtain ⟨t0, run0, pc0, keep0, at24, p1, p2⟩ := inv.live_range seekCode k2 hj dem room
      have ok := inv.joinOk k k1 hj (fun _ h => by cases h)
      obtain ⟨rc, _⟩ := ok.suspended dem
      have o2 : 2 ≤ otherChild k (st k) := by unfold otherChild; omega
      have o3 : otherChild k (st k) < 824 := by unfold otherChild; omega
      obtain ⟨_, small⟩ := step_small hj (by rw [← ok.other]; exact inv.heap.bound _ o2 o3)
      obtain ⟨u, n', run, keep, x4, x13, x14, x20, cur20, out⟩ :=
        draw_at seekCode (inv.heap.congr keep0.mem) inv.shape pc0
          (by rw [keep0.regs .x7 (by decide)]; exact inv.mode) at24 k1 hj (by omega)
          (Nat.le_of_eq ok.other.symm) p2 (by omega)
      rcases out with ⟨upc, hn⟩ | ⟨upc, i, hi, hn, x16, _, _, _⟩
      · obtain ⟨v, o, runv, inv', hmu'⟩ :=
          inv.live_exhaust seekCode k2 hj dem run0 keep0 at24 run keep upc x4 x13 hn
        exact (FixedSegment.steps runv (next _ v c _ _ (by omega) inv')).weaken le_rfl (by omega)
      · obtain ⟨v, o, seg, ho, inv', hmu', hbeta⟩ :=
          inv.live_match seekCode tips twins hash k2 hj dem room run0 keep0 at24 run keep upc x4
            x14 x20 cur20 hi hn x16
        have tail := next _ v _ st _ (by omega) inv'
        exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)
  | resume k =>
    have k2 : 2 ≤ k := inv.range.2.2 k rfl
    have hk : k < 824 := inv.range.2.1
    have rcv := inv.received k rfl
    obtain ⟨t0, run0, pc0, keep0, at24⟩ := inv.resume_range seekCode
    have o2 : 2 ≤ otherChild (k/2) (st (k/2)) := by unfold otherChild; omega
    have o3 : otherChild (k/2) (st (k/2)) < 824 := by unfold otherChild; omega
    obtain ⟨xlt, small⟩ :=
      step_small (j := k/2) (x := st (k/2)) (by omega) (by rw [← rcv.other]; exact inv.heap.bound _ o2 o3)
    have rc : c (drawChild (k/2) (st (k/2))) = st (k/2) / 2 + 1 := by
      rw [← rcv.child]; exact rcv.count
    obtain ⟨u, n', run, keep, x4, x13, x14, x20, cur20, out⟩ :=
      draw_at (j := k/2) seekCode (inv.heap.congr keep0.mem) inv.shape pc0
        (by rw [keep0.regs .x7 (by decide)]; exact inv.mode) at24 (by omega) (by omega)
        (by rw [rc]; omega) (Nat.le_of_eq rcv.other.symm) (Nat.zero_le _) (by omega)
    rcases out with ⟨upc, hn⟩ | ⟨upc, i, hi, hn, x16, _, _, _⟩
    · obtain ⟨v, o, runv, inv', hmu'⟩ :=
        inv.resume_exhaust seekCode t0 run0 keep0 run keep upc x4 x13 at24 (by rw [hn]; simp)
      exact (FixedSegment.steps runv (next _ v c _ _ (by omega) inv')).weaken le_rfl (by omega)
    · by_cases root : k/2 = 1
      · have j1 : joinCost r 1 (st 1) (cur 1) ≤ mu r (.resume k) c st cur :=
          joinCost_le_mu le_rfl (by decide)
        have jc := joinCost_ge (r := r) (j := 1) (x := st 1) (by rw [← root]; exact xlt) (cur 1)
        rw [inv.fresh] at jc j1
        simp only [if_true, Nat.add_zero] at jc
        have ow : owed (st 1) ≤ st 1 / 2 + 1 := by unfold owed; omega
        have hi1 : i < owed (st 1) := by rw [← root]; omega
        have cost : 6 + n' ≤ mu r (.resume k) c st cur := by unfold stepCost at jc; omega
        have ex : ExitR b r M u (mu r (.resume k) c st cur - (6 + n')) (beta c) :=
          ⟨.resume k, s, c, st, cur, 6 + n', inv, rfl, by omega, .inr ⟨k, i, rfl, root,
            keep0.trans keep, upc,
            ⟨by rw [x4, at24.ptr, root], by rw [x14, at24.side, root],
              by rw [x16, root, Nat.zero_add], by rw [x20, cur20, root]⟩, hi1,
            by rw [x13, at24.step, root], by omega⟩⟩
        refine (FixedSegment.steps run0 (FixedSegment.steps run (cont u _ _ ex))).weaken
          (by omega) ?_
        omega
      · obtain ⟨v, o, seg, ho, inv', hmu', hbeta⟩ :=
          inv.resume_match seekCode tips twins hash (by omega) run0 keep0 at24 run keep upc x4
            x14 x20 cur20 (by omega) (by omega) x16
        have tail := next _ v _ st _ (by omega) inv'
        exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)

#print axioms Inv.run_cont

end Alias29.U2752.SignerLog.HT3Walk
