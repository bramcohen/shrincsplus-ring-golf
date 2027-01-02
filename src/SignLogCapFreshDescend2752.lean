import SignLogCapFreshDraw2752
import SignLogUntilPrefix2752

/-!
13-step fresh root descent through a punctured 18-word code slice into a stopped interpreter
`Prefix` (`docs/reduction/SignLogCapFreshDescend2752.md`).

For any image `im` carrying `CapSeekWindow im base` (which assumes only word `0` and words `6..32`,
leaving words `1..5` unconstrained where `code`, `middleCode`, and `ownerCode` differ at word `3`),
we assemble the punctured 18-word slice `descendSlice base` containing `part 0 1` at word `0`,
five undecodable zero words at `1..5`, and `part 6 12` at words `6..17`. Running the four symbolic
blocks (`rootTest`, `children`, `batchTest`, `descend`) on `descendSlice base` proves that every
visited pre-step PC lies in `[base, base + 4 * 18)` and agrees with `fetch im`, lifting the 13
ordinary steps directly to `Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Prefix im hsh stop s t 13`
whenever `stop` is clear on `[base, base + 4 * 18)`.
-/

namespace Alias29.U2752.LogHeads.FreshDraw

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix)
open TopSeek

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def pad (p : Word) : Nat := (p.toNat - 0x1000) / 4

/-- Punctured 18-word `_read` prefix covering word `0` (`rootTest`) and words `6..17`
(`children`, `batchTest`, `descend`), with undecodable zero words at `1..5`. -/
def descendWords : List (BitVec 32) :=
  part 0 1 ++ List.replicate 5 (0 : BitVec 32) ++ part 6 12

/-- Isolated code image placing `descendWords` at `base` and zeros below `base`. -/
def descendSlice (base : Word) : Image :=
  ⟨List.replicate (pad base) (0 : BitVec 32) ++ descendWords, []⟩

private theorem descendWords_len : descendWords.length = 18 := by decide

private theorem descendWords_gap {k : Nat} (h1 : 1 ≤ k) (h6 : k < 6) :
    descendWords[k]? = some (0 : BitVec 32) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem descendSlice_codeAt {im : Image} {base : Word}
    (c : CapSeekWindow im base) (limit : base.toNat + 4 * 18 < 2 ^ 64) :
    CodeAt (descendSlice base) base descendWords := by
  have hloc0 : loc base 0 = base := by
    unfold loc; rw [Nat.mul_zero]; exact BitVec.add_zero base
  have cRoot0 : CodeAt im base (part 0 1) := hloc0 ▸ c.atRoot
  refine ⟨cRoot0.1, cRoot0.2.1, by simpa [descendWords_len] using limit, ?_⟩
  change descendWords <+: (List.replicate (pad base) (0 : BitVec 32) ++ descendWords).drop (pad base)
  simp

private theorem descendSlice_joinSlice {im : Image} {base : Word}
    (c : CapSeekWindow im base) (limit : base.toNat + 4 * 18 < 2 ^ 64)
    (off n : Nat) (hb : off + n ≤ 12)
    (hsame : ((part 6 12).drop off).take n = part (6 + off) n) :
    CodeAt (descendSlice base) (loc base (6 + off)) (part (6 + off) n) := by
  have cAll := descendSlice_codeAt c limit
  have cJoin12 : CodeAt (descendSlice base) (loc base 6) (part 6 12) :=
    CodeAt.sub cAll 6 12 (by decide)
  have hsub := CodeAt.sub cJoin12 off n hb
  change CodeAt (descendSlice base) (loc (loc base 6) off) _ at hsub
  rwa [loc_add, hsame] at hsub

private theorem descendSlice_fetch {im : Image} {base : Word} {u : MachineState} {i : Instruction}
    (c : CapSeekWindow im base) (limit : base.toNat + 4 * 18 < 2 ^ 64)
    (op : fetch (descendSlice base) u = some i) :
    fetch im u = some i ∧ base.toNat ≤ u.pc.toNat ∧ u.pc.toNat < base.toNat + 4 * 18 := by
  have hloc0 : loc base 0 = base := by
    unfold loc; rw [Nat.mul_zero]; exact BitVec.add_zero base
  obtain ⟨lo, align, _, ys0, tail0⟩ : CodeAt im base (part 0 1) := hloc0 ▸ c.atRoot
  change part 0 1 ++ ys0 = im.code.drop (pad base) at tail0
  have cJoin12 : CodeAt im (loc base 6) (part 6 12) := by
    have h := CodeAt.sub c.atJoin 0 12 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h
    exact h
  obtain ⟨_, _, _, ys6, tail6⟩ := cJoin12
  have hloc6_toNat : (loc base 6).toNat = base.toNat + 24 := by
    have hlim := limit
    simp only [Nat.reducePow] at hlim
    unfold loc
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 (4 * 6)).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)]
  have hpad6 : ((loc base 6).toNat - 0x1000) / 4 = pad base + 6 := by
    rw [hloc6_toNat]; unfold pad; omega
  rw [hpad6] at tail6
  unfold fetch at op ⊢
  split at op
  next good =>
    rw [if_pos good]
    let j := (u.pc.toNat - 0x1000) / 4
    cases w : (descendSlice base).code[j]? with
    | none =>
      rw [show (descendSlice base).code[(u.pc.toNat - 0x1000) / 4]? = none from w] at op
      cases op
    | some a =>
      have dec : decodeInstruction a = some i := by
        rw [show (descendSlice base).code[(u.pc.toNat - 0x1000) / 4]? = some a from w] at op
        exact op
      change (List.replicate (pad base) (0 : BitVec 32) ++ descendWords)[j]? = some a at w
      have lower : pad base ≤ j := by
        by_contra! lt
        rw [List.getElem?_append_left (by simpa using lt), List.getElem?_replicate,
          if_pos lt] at w
        have : a = 0 := (Option.some.inj w).symm
        subst a
        exact absurd dec (by change none = some i → False; simp)
      rw [List.getElem?_append_right (by simpa using lower), List.length_replicate] at w
      have upper : j - pad base < 18 := by
        by_contra! bad
        rw [List.getElem?_eq_none (by simpa [descendWords_len] using bad)] at w
        cases w
      have agree : im.code[j]? = some a := by
        by_cases hk0 : j - pad base = 0
        · rw [hk0] at w
          have w0 : (part 0 1)[0]? = some a := w
          have e : (im.code.drop (pad base))[0]? = some a := by
            rw [← tail0, List.getElem?_append_left (by decide), w0]
          rw [List.getElem?_drop, Nat.add_zero, show pad base = j by omega] at e
          exact e
        · by_cases hk6 : j - pad base < 6
          · have hz := descendWords_gap (by omega) hk6
            rw [hz] at w
            have : a = 0 := (Option.some.inj w).symm
            subst a
            exact absurd dec (by change none = some i → False; simp)
          · rw [show descendWords =
                (part 0 1 ++ List.replicate 5 (0 : BitVec 32)) ++ part 6 12 from rfl,
              List.getElem?_append_right
                (by change 6 ≤ j - pad base; omega),
              show (part 0 1 ++ List.replicate 5 (0 : BitVec 32)).length = 6 from rfl] at w
            have e : (im.code.drop (pad base + 6))[j - pad base - 6]? = some a := by
              rw [← tail6,
                List.getElem?_append_left (by change j - pad base - 6 < 12; omega), w]
            rw [List.getElem?_drop,
              show pad base + 6 + (j - pad base - 6) = j by omega] at e
            exact e
      rw [show im.code[(u.pc.toNat - 0x1000) / 4]? = some a from agree]
      refine ⟨dec, ?_⟩
      unfold pad at lower upper
      unfold j at lower upper
      omega
  next => cases op

private theorem descendSlice_toGuarded
    {im : Image} {base : Word} {s t : MachineState} {n cyc : Nat}
    (c : CapSeekWindow im base) (hsh : Hash) (stop : MachineState → Prop)
    (free : ∀ u : MachineState,
      base.toNat ≤ u.pc.toNat → u.pc.toNat < base.toNat + 4 * 18 → ¬ stop u)
    (limit : base.toNat + 4 * 18 < 2 ^ 64)
    (run : Steps (descendSlice base) s n cyc t) :
    Steps im s n cyc t ∧ Prefix im hsh stop s t n := by
  induction run with
  | refl => exact ⟨.refl _, Prefix.refl⟩
  | step op step _ ih =>
    obtain ⟨same, lo, hi⟩ := descendSlice_fetch c limit op
    exact ⟨.step same step ih.1, by
      simpa only [Nat.add_comm] using
        (Prefix.ordinary (h := hsh) (free _ lo hi) same step).trans ih.2⟩

/-- 13-step fresh root descent on the punctured 18-word slice `descendSlice base`. -/
theorem root_fresh_descend_slice
    {im : Image} {base rootAddr : Word} {s : MachineState} {step : Nat}
    (c : CapSeekWindow im base) (pc : s.pc = base) (h : RootFresh s rootAddr step)
    (limit : base.toNat + 4 * 18 < 2 ^ 64) :
    ∃ t, Steps (descendSlice base) s 13 13 t ∧ t.pc = base ∧
      t.getReg .x4 = drawChild rootAddr step ∧
      t.getReg .x9 = drawChild rootAddr step ∧
      t.getReg .x8 = peerChild rootAddr step ∧
      t.getReg .x13 = BitVec.ofNat 64 step ∧
      t.getReg .x14 = BitVec.ofNat 64 (step % 2) ∧
      t.getReg .x16 = 0 ∧
      Kept s t ∧ RootState t rootAddr step ∧ word t rootAddr 28 = 0 := by
  have cAll := descendSlice_codeAt c limit
  have cRoot : CodeAt (descendSlice base) (loc base 0) (part 0 1) :=
    CodeAt.sub cAll 0 1 (by decide)
  let a := out base 0 rootTest.res s
  have pc0 : s.pc = loc base 0 := by rw [loc, Nat.mul_zero, BitVec.add_zero]; exact pc
  have s0 : Steps (descendSlice base) s 1 1 a :=
    symRun_reloc rootTest rfl cRoot s pc0 trivial
  have apc : a.pc = loc base (if TopSeek.root s then 6 else 1) :=
    TopSeek.branch 0x1018 0x1004 rfl (by decide) (by decide)
  have hroot : TopSeek.root s = true := by
    rw [TopSeek.root, h.atRootReg, h.rootReg, beq_self_eq_true]
  rw [if_pos hroot] at apc
  have ka : Kept s a := TopSeek.kept rfl rfl
  have span : Span (a.getReg .x4) 64 := by
    change Span (s.getReg .x4) 64
    rw [h.atRootReg]; exact h.layout.rootSpan
  let b := out base 6 children.res a
  have cChild := descendSlice_joinSlice c limit 0 9 (by decide) rfl
  have s1 : Steps (descendSlice base) a 9 9 b :=
    symRun_reloc children rfl (by simpa using cChild) a apc (by
      simp only [Result.obligs, children.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact ⟨span.load 28 (by decide) (by decide), span.load 16 (by decide) (by decide),
        span.1, span.load 24 (by decide) (by decide)⟩)
  have bpc : b.pc = loc base (if TopSeek.live a then 24 else 15) :=
    TopSeek.branch 0x1048 0x1024 rfl (by decide) (by decide)
  have fa (off : Nat) : TopSeek.field a off = word s rootAddr off := by
    change word a (s.getReg .x4) off = _
    rw [h.atRootReg, word, MachineState.getMem, ka.mem]; rfl
  have hlive : TopSeek.live a = false := by rw [TopSeek.live, fa 28, h.curZero]; rfl
  rw [if_neg (by simp [hlive])] at bpc
  have kb : Kept s b := ka.trans (TopSeek.kept rfl rfl)
  let d := out base 15 batchTest.res b
  have cBatch := descendSlice_joinSlice c limit 9 1 (by decide) rfl
  have s2 : Steps (descendSlice base) b 1 1 d :=
    symRun_reloc batchTest rfl cBatch b bpc trivial
  have dpc : d.pc = loc base (if TopSeek.batch b then 55 else 16) :=
    TopSeek.branch 0x10a0 0x1004 rfl (by decide) (by decide)
  have hbatch : TopSeek.batch b = false := by
    rw [TopSeek.batch, kb.regs .x7 (by decide), h.lazyMode]; rfl
  rw [if_neg (by simp [hbatch])] at dpc
  have kd : Kept s d := kb.trans (TopSeek.kept rfl rfl)
  let t := out base 16 descend.res d
  have cDesc := descendSlice_joinSlice c limit 10 2 (by decide) rfl
  have s3 : Steps (descendSlice base) d 2 2 t :=
    symRun_reloc descend rfl cDesc d dpc trivial
  have tpc : t.pc = base := by
    have hd : t.pc = loc base 0 := TopSeek.dest (x := 0xfc0) rfl (by decide)
    rwa [loc, Nat.mul_zero, BitVec.add_zero] at hd
  have kt : Kept s t := kd.trans (TopSeek.kept rfl rfl)
  have hdraw : TopSeek.draw a = drawChild rootAddr step := by
    rw [TopSeek.draw, fa 16, fa 24, h.leftPtr, h.offsetWord]; rfl
  have hother : TopSeek.other a = peerChild rootAddr step := by
    rw [TopSeek.other, fa 16, fa 24, h.leftPtr, h.otherOffsetWord]; rfl
  refine ⟨t, ((s0.trans s1).trans s2).trans s3, tpc, ?_, ?_, ?_, ?_, ?_, ?_,
    kt, h.toRootState.of_kept kt, ?_⟩
  · change TopSeek.draw a = _; exact hdraw
  · change TopSeek.draw a = _; exact hdraw
  · change TopSeek.other a = _; exact hother
  · change TopSeek.field a 24 = _; rw [fa 24, h.stepWord]
  · change TopSeek.side (TopSeek.field a 24) = _; rw [fa 24, h.sideWord]
  · change TopSeek.field a 28 = _; rw [fa 28, h.curZero]
  · rw [word, MachineState.getMem, kt.mem]; exact h.curZero

/-- 13-step PC-bounded fresh root descent ending in a stopped interpreter `Prefix`
(`base.toNat ≤ u.pc.toNat < base.toNat + 4 * 18` at every visited PC). -/
theorem root_fresh_descend_guarded
    {im : Image} {base rootAddr : Word} {s : MachineState} {step : Nat}
    (c : CapSeekWindow im base) (pc : s.pc = base) (h : RootFresh s rootAddr step)
    (hsh : Hash) (stop : MachineState → Prop)
    (free : ∀ u, base.toNat ≤ u.pc.toNat → u.pc.toNat < base.toNat + 4 * 18 → ¬ stop u)
    (limit : base.toNat + 4 * 18 < 2 ^ 64) :
    ∃ t, Steps im s 13 13 t ∧ Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Prefix im hsh stop s t 13 ∧
      t.pc = base ∧
      t.getReg .x4 = drawChild rootAddr step ∧
      t.getReg .x9 = drawChild rootAddr step ∧
      t.getReg .x8 = peerChild rootAddr step ∧
      t.getReg .x13 = BitVec.ofNat 64 step ∧
      t.getReg .x14 = BitVec.ofNat 64 (step % 2) ∧
      t.getReg .x16 = 0 ∧
      Kept s t ∧ RootState t rootAddr step ∧ word t rootAddr 28 = 0 := by
  obtain ⟨t, run, rest⟩ := root_fresh_descend_slice c pc h limit
  obtain ⟨steps,path⟩ := descendSlice_toGuarded c hsh stop free limit run
  exact ⟨t,steps,path,rest⟩

theorem root_fresh_descend_prefix
    {im : Image} {base rootAddr : Word} {s : MachineState} {step : Nat}
    (c : CapSeekWindow im base) (pc : s.pc = base) (h : RootFresh s rootAddr step)
    (hsh : Hash) (stop : MachineState → Prop)
    (free : ∀ u, base.toNat ≤ u.pc.toNat → u.pc.toNat < base.toNat + 4 * 18 → ¬ stop u)
    (limit : base.toNat + 4 * 18 < 2 ^ 64) :
    ∃ t, Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Prefix im hsh stop s t 13 ∧
      t.pc = base ∧
      t.getReg .x4 = drawChild rootAddr step ∧
      t.getReg .x9 = drawChild rootAddr step ∧
      t.getReg .x8 = peerChild rootAddr step ∧
      t.getReg .x13 = BitVec.ofNat 64 step ∧
      t.getReg .x14 = BitVec.ofNat 64 (step % 2) ∧
      t.getReg .x16 = 0 ∧
      Kept s t ∧ RootState t rootAddr step ∧ word t rootAddr 28 = 0 := by
  obtain ⟨t, _, path, rest⟩ := root_fresh_descend_guarded c pc h hsh stop free limit
  exact ⟨t,path,rest⟩

#print axioms root_fresh_descend_slice
#print axioms root_fresh_descend_guarded
#print axioms root_fresh_descend_prefix

end Alias29.U2752.LogHeads.FreshDraw
