import SignLogHT3WalkFirst2752
import SignLogHT3LowJoin2752

/-! See docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Frame-5 handoff and the closing budget".

The walk's frame-5 cut, `Five`, read in the launch's terms.

* `First.handoff` : from `First sk h r` and `Five 0x5a3c r Frames.modulus t`, some
  `Low.Handoff t z` (pc 0x5cb8, the installed layout, the frame-5 header, `FrameFive.Input t z`
  and the resume levels three and four ready).
* `Low.blocks_le` : `blocks z ≤ 34,700`.
* `Low.phi_le` : `phi z ≤ 3,145,764,721`, the value at all counts zero.
-/
namespace Alias29.U2752.SignerLog.HT3Return.Low
open HT3
set_option autoImplicit false

theorem blocks_le (z : FrameFive.Sizes) : blocks z ≤ 34700 := by
  unfold blocks; omega

private theorem node_le (c n : Nat) : node c n ≤ node c 0 := by
  have t0 : tri 0 = 0 := rfl
  unfold node; rw [t0]; omega

theorem phi_le (z : FrameFive.Sizes) : phi z ≤ 3145764721 := by
  have k : node 7183 0 + node 7183 0 + node 1492 0 + node 1492 0 + 9*(7183^2+1492^2) =
      3145764721 := by decide
  unfold phi
  have := node_le 7183 z.k
  have := node_le 7183 z.r
  have := node_le 1492 z.old4
  have := node_le 1492 z.old5
  omega

#print axioms blocks_le
#print axioms phi_le
end Alias29.U2752.SignerLog.HT3Return.Low

namespace Alias29.U2752.HT3.Launch.First
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.HT3Walk (Five JAt CutAddr cut_read listStart cap otherChild otherChild_cases
  jkept frame_nat read_start)
open TopBatch (read)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

variable {sk : SecretKey} {h : Hash} {r t : MachineState}

private theorem caps : cap 2 = 7183 ∧ cap 3 = 7183 ∧ cap 4 = 1492 ∧ cap 5 = 1492 ∧
    cap 6 = 1492 ∧ cap 7 = 1492 ∧ cap 8 = 543 ∧ cap 9 = 543 ∧ cap 10 = 543 ∧ cap 11 = 543 := by
  decide

theorem handoff (a : First sk h r) (x5 : Five 0x5a3c r Frames.modulus t) :
    ∃ z, SignerLog.HT3Return.Low.Handoff t z := by
  obtain ⟨c, st, cr, q, ht, -⟩ := x5
  obtain ⟨c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := caps
  have outs := a.outsAt
  have rd : ∀ x, CutAddr x → read t x = read r x := fun x hx => cut_read ht a.shape outs hx
  have fixedC : ∀ x ∈ 0x920f4 :: Before.fixed, CutAddr x := by decide
  have gC : ∀ x ∈ Grandchild.extra, CutAddr x := by decide
  have fC : ∀ x ∈ FrameFive.extra, CutAddr x := by decide
  have sC : ∀ x ∈ Resume.starts, CutAddr x := by decide
  have sub : ∀ i ∈ Before.stable, i ∈ jkept := by decide
  have keep : Before.Preserved r t :=
    ⟨fun i hi => ht.regs i (sub i hi), (ht.heap.outside _ ht.free).trans ht.link,
      fun x hx => rd x (fixedC x hx)⟩
  have inst := a.installed_at keep (fun x hx => rd x (gC x hx))
  have hdr := a.header_at (fun x hx => rd x (fC x hx))
  have ret : Resume.retained r t := fun x hx => rd x (sC x hx)
  -- the layout constants at the entry
  have ins := a.installed
  have hs := ins.initial.staticWords
  obtain ⟨_, _, hp, same⟩ := ins.previous
  have gh := Grandchild.header hp same
  have fh := a.header
  have ls : ∀ j, j < 824 → listStart r j = read r (0x92000 + 64 * j) := fun j hj => by
    rw [← frame_nat (j := j) (by omega)]; exact (read_start r hj).symm
  have l2 : listStart r 2 = 0xc0000 := (ls 2 (by decide)).trans hs.start2
  have l3 : listStart r 3 = 0x13e438 := (ls 3 (by decide)).trans hs.start3
  have l4 : listStart r 4 = 0x1bc870 := (ls 4 (by decide)).trans gh.start
  have l5 : listStart r 5 = 0x1d6c10 := (ls 5 (by decide)).trans gh.five
  have o6 : read r (0x92000 + 64 * 6 + 48) = 0x2084b0 := hs.out6
  have o7 : read r (0x92000 + 64 * 7 + 48) = 0x222850 := hs.out7
  have o8 : read r (0x92000 + 64 * 8 + 48) = 0x22deb0 := gh.left
  have o9 : read r (0x92000 + 64 * 9 + 48) = 0x237768 := gh.right
  have o10 : read r (0x92000 + 64 * 10 + 48) = 0x241020 := fh.left
  have o11 : read r (0x92000 + 64 * 11 + 48) = 0x24a8d8 := fh.right
  -- counts below the cut
  obtain ⟨k2, b2⟩ := ht.countAt (j := 2) (by decide) (by decide) (by decide)
  obtain ⟨k3, b3⟩ := ht.countAt (j := 3) (by decide) (by decide) (by decide)
  obtain ⟨k4, b4⟩ := ht.countAt (j := 4) (by decide) (by decide) (by decide)
  obtain ⟨k5, b5⟩ := ht.countAt (j := 5) (by decide) (by decide) (by decide)
  rw [l2] at k2; rw [l3] at k3; rw [l4] at k4; rw [l5] at k5
  -- the completed children's outputs
  obtain ⟨n6, b6, u6, w6⟩ := ht.childOut outs (k := 6) (by decide) (by decide)
  obtain ⟨n7, b7, u7, w7⟩ := ht.childOut outs (k := 7) (by decide) (by decide)
  obtain ⟨n8, b8, u8, w8⟩ := ht.childOut outs (k := 8) (by decide) (by decide)
  obtain ⟨n9, b9, u9, w9⟩ := ht.childOut outs (k := 9) (by decide) (by decide)
  obtain ⟨n10, b10, u10, w10⟩ := ht.childOut outs (k := 10) (by decide) (by decide)
  obtain ⟨n11, b11, u11, w11⟩ := ht.childOut outs (k := 11) (by decide) (by decide)
  rw [o6] at u6 w6; rw [o7] at u7 w7; rw [o8] at u8 w8; rw [o9] at u9 w9
  rw [o10] at u10 w10; rw [o11] at u11 w11
  -- the saved joins at frames 2, 3 and 4
  obtain ⟨s2, y2⟩ := ht.savedJoin (j := 2) (by decide) (by decide)
  obtain ⟨s3, y3⟩ := ht.savedJoin (j := 3) (by decide) (by decide)
  obtain ⟨s4, y4⟩ := ht.savedJoin (j := 4) (by decide) (by decide)
  have e4 : 2 * cap (2 * 2) = 2984 := by rw [show 2 * 2 = 4 from rfl, c4]
  have e6 : 2 * cap (2 * 3) = 2984 := by rw [show 2 * 3 = 6 from rfl, c6]
  have e8 : 2 * cap (2 * 4) = 1086 := by rw [show 2 * 4 = 8 from rfl, c8]
  rw [e4] at s2 y2; rw [e6] at s3 y3; rw [e8] at s4 y4
  let z : FrameFive.Sizes := ⟨c 2, c 3, c 4, c 5, n6, n7, n8, n9, n10, n11,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩
  have pend : PendingRead.cur t = 0 ∨ (PendingRead.step t < 2984 ∧ PendingRead.Address
      (PendingRead.cur t)) := by
    rcases y2 with y | ⟨lt, a1, _, a3, i, e⟩
    · exact .inl y
    · refine .inr ⟨lt, a1, ?_, a3⟩
      change read t (0x92000 + 64 * 2 + 28) % 32 = 16
      rcases otherChild_cases 2 (st 2) with o | o <;> rw [o] at e
      · rw [e, l4]; omega
      · rw [e, l5]; omega
  have input : FrameFive.Input t z :=
    ⟨ht.ptr.trans (by decide), by rw [ht.mode]; decide, k2, k3, k4, k5, u6, u7, u8, u9, u10,
      u11, w6, w7, w8, w9, w10, w11, s2, pend⟩
  have three : Resume.Lists .three t := by
    obtain ⟨i6, hi6, e6'⟩ := ht.kidList (j := 6) (by decide) (by decide)
    obtain ⟨i7, hi7, e7'⟩ := ht.kidList (j := 7) (by decide) (by decide)
    refine ⟨⟨i6, by rw [c6] at hi6; exact hi6, e6'⟩, ⟨i7, by rw [c7] at hi7; exact hi7, e7'⟩,
      s3, ?_⟩
    rcases y3 with y | ⟨lt, a1, a2, a3, _⟩
    · exact .inl y
    · exact .inr ⟨lt, a1, a2, a3⟩
  have four : Resume.Lists .four t := by
    obtain ⟨i8, hi8, e8'⟩ := ht.kidList (j := 8) (by decide) (by decide)
    obtain ⟨i9, hi9, e9'⟩ := ht.kidList (j := 9) (by decide) (by decide)
    refine ⟨⟨i8, by rw [c8] at hi8; exact hi8, e8'⟩, ⟨i9, by rw [c9] at hi9; exact hi9, e9'⟩,
      by change read t (0x92000 + 64 * 4 + 24) ≤ 2984; omega, ?_⟩
    rcases y4 with y | ⟨lt, a1, a2, a3, _⟩
    · exact .inl y
    · exact .inr ⟨by change read t (0x92000 + 64 * 4 + 24) < 2984; omega, a1, a2, a3⟩
  exact ⟨z, ht.pc.trans (by decide), inst, hdr, input, a.ready_at ret four,
    a.ready_at ret three⟩

#print axioms handoff
end Alias29.U2752.HT3.Launch.First
