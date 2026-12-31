import WordMem
import TopSeekRows
import TopSeekPartner

/-! See docs/reduction/SignLogCapFreshDraw2752.md. -/
namespace Alias29.U2752.LogHeads.FreshDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

section Subtree

/-- Binary-heap subtree membership: `InSubtree anc m` holds when `anc` is an ancestor of `m`
under `k ↦ 2 * k` and `k ↦ 2 * k + 1`. -/
inductive InSubtree (anc : Nat) : Nat → Prop where
  | refl : InSubtree anc anc
  | left {k : Nat} : InSubtree anc k → InSubtree anc (2 * k)
  | right {k : Nat} : InSubtree anc k → InSubtree anc (2 * k + 1)

theorem InSubtree.le {anc m : Nat} (h : InSubtree anc m) : anc ≤ m := by
  induction h with
  | refl => exact Nat.le_refl _
  | left _ ih => omega
  | right _ ih => omega

theorem InSubtree.parent {anc m : Nat} (h : InSubtree anc m) (hne : m ≠ anc) :
    InSubtree anc (m / 2) := by
  cases h with
  | refl => exact absurd rfl hne
  | @left k _ =>
    have hd : (2 * k) / 2 = k := by omega
    rwa [hd]
  | @right k _ =>
    have hd : (2 * k + 1) / 2 = k := by omega
    rwa [hd]

theorem InSubtree.of_parent {anc m : Nat} (h : InSubtree anc (m / 2)) :
    InSubtree anc m := by
  rcases (by omega : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1) with he | ho
  · rw [he]; exact .left h
  · rw [ho]; exact .right h

theorem inSubtree_iff_parent {anc m : Nat} (hlt : anc < m) :
    InSubtree anc m ↔ InSubtree anc (m / 2) :=
  ⟨fun h => h.parent (by omega), fun h => InSubtree.of_parent h⟩

theorem subtree_two_three_disjoint : ∀ m : Nat, ¬ (InSubtree 2 m ∧ InSubtree 3 m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rintro ⟨h2, h3⟩
    have hge3 : 3 ≤ m := h3.le
    have h2p : InSubtree 2 (m / 2) := h2.parent (by omega)
    by_cases hm3 : m = 3
    · subst hm3
      have : 2 ≤ (3 : Nat) / 2 := h2p.le
      omega
    · have h3p : InSubtree 3 (m / 2) := h3.parent hm3
      exact ih (m / 2) (by omega) ⟨h2p, h3p⟩

theorem subtree_two_or_three : ∀ m : Nat, 2 ≤ m → InSubtree 2 m ∨ InSubtree 3 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h2 : m = 2
    · subst h2; exact .inl .refl
    by_cases h3 : m = 3
    · subst h3; exact .inr .refl
    have hp : 2 ≤ m / 2 := by omega
    rcases ih (m / 2) (by omega) hp with hL | hR
    · exact .inl (InSubtree.of_parent hL)
    · exact .inr (InSubtree.of_parent hR)

theorem parent_eq_one_iff {m : Nat} (hm : 2 ≤ m) : m / 2 = 1 ↔ m = 2 ∨ m = 3 := by
  omega

end Subtree

section Window

open TopSeek

/-- The three unchanged slices of `_read` present in all six paid Wagner trees of the capped signer:
`rootTest` at word `0`, `children .. starts` at words `6..32`, and `increment` at words `51..54`. -/
structure CapSeekWindow (im : Image) (base : Word) : Prop where
  atRoot : CodeAt im (loc base 0) (part 0 1)
  atJoin : CodeAt im (loc base 6) (part 6 27)
  atAdv : CodeAt im (loc base 51) (part 51 4)

theorem loc_add (base : Word) (a b : Nat) :
    loc (loc base a) b = loc base (a + b) := by
  unfold loc
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp [Nat.mul_add, Nat.add_mod]

theorem CapSeekWindow.of_front_adv {im : Image} {base : Word} {front : List (BitVec 32)}
    (hlen : front.length = 33)
    (h0 : (front.drop 0).take 1 = part 0 1)
    (h6 : (front.drop 6).take 27 = part 6 27)
    (cFront : CodeAt im base front)
    (cAdv : CodeAt im (loc base 51) (part 51 4)) :
    CapSeekWindow im base where
  atRoot := by
    have hsub := CodeAt.sub cFront 0 1 (by omega)
    rwa [h0] at hsub
  atJoin := by
    have hsub := CodeAt.sub cFront 6 27 (by omega)
    rwa [h6] at hsub
  atAdv := cAdv

theorem CapSeekWindow.of_code {im : Image} {base : Word} (c : CodeAt im base code) :
    CapSeekWindow im base :=
  CapSeekWindow.of_front_adv (front := code.take 33) (by decide) rfl rfl
    (by simpa [part] using CodeAt.sub c 0 33 (by decide))
    (CodeAt.sub c 51 4 (by decide))

theorem CapSeekWindow.of_ownerCode {im : Image} {base : Word} (c : CodeAt im base ownerCode) :
    CapSeekWindow im base :=
  CapSeekWindow.of_front_adv (front := ownerCode.take 33) (by decide) rfl rfl
    (by simpa using CodeAt.sub c 0 33 (by decide))
    (by
      have hsub := CodeAt.sub c 51 4 (by decide)
      rwa [show (ownerCode.drop 51).take 4 = part 51 4 from rfl] at hsub)

theorem CapSeekWindow.of_middleCode {im : Image} {base : Word} (c : CodeAt im base middleCode) :
    CapSeekWindow im base :=
  CapSeekWindow.of_front_adv (front := middleCode.take 33) (by decide) rfl rfl
    (by simpa using CodeAt.sub c 0 33 (by decide))
    (by
      have hsub := CodeAt.sub c 51 4 (by decide)
      rwa [show (middleCode.drop 51).take 4 = part 51 4 from rfl] at hsub)

theorem CapSeekWindow.of_shared {im : Image} {base : Word} (c : Shared im base) :
    CapSeekWindow im base := by
  rcases c with h | h | h
  · exact .of_code h
  · exact .of_ownerCode h
  · exact .of_middleCode h

theorem CapSeekWindow.joinSlice {im : Image} {base : Word} (c : CapSeekWindow im base)
    (off n : Nat) (hb : off + n ≤ 27)
    (hsame : ((part 6 27).drop off).take n = part (6 + off) n) :
    CodeAt im (loc base (6 + off)) (part (6 + off) n) := by
  have hsub := CodeAt.sub c.atJoin off n hb
  change CodeAt im (loc (loc base 6) off) _ at hsub
  rwa [loc_add, hsame] at hsub

end Window

section RootAddresses

open TopSeek

def drawChild (rootAddr : Word) (step : Nat) : Word :=
  rootAddr + 64 + BitVec.ofNat 64 (64 * (step % 2))

def peerChild (rootAddr : Word) (step : Nat) : Word :=
  rootAddr + 64 + BitVec.ofNat 64 (64 * (1 - step % 2))

/-- Root-frame alignment, room for the root (`rootAddr`), left child (`rootAddr + 64`),
and right child (`rootAddr + 128`), and 64-byte sibling toggle. -/
structure RootLayout (rootAddr : Word) : Prop where
  mod128 : rootAddr.toNat % 128 = 64
  bound : rootAddr.toNat + 192 ≤ MEMORY_BYTES
  siblingXor : ∀ b < 2,
    ((rootAddr + 64 + BitVec.ofNat 64 (64 * b)) ^^^ (64 : Word)) =
      rootAddr + 64 + BitVec.ofNat 64 (64 * (1 - b))

theorem lower_root_valid : RootLayout 0x92040 :=
  ⟨by decide, by unfold MEMORY_BYTES; decide, by decide⟩

theorem owner_root_valid : RootLayout 0x101040 :=
  ⟨by decide, by unfold MEMORY_BYTES; decide, by decide⟩

theorem RootLayout.lt2_64 {rootAddr : Word} (h : RootLayout rootAddr) :
    rootAddr.toNat + 192 < 2 ^ 64 := by
  have hb := h.bound
  unfold MEMORY_BYTES at hb
  omega

theorem RootLayout.drawChild_toNat {rootAddr : Word} (h : RootLayout rootAddr) (step : Nat) :
    (drawChild rootAddr step).toNat = rootAddr.toNat + 64 + 64 * (step % 2) := by
  have hlt := h.lt2_64
  have hm : step % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold drawChild
  rw [BitVec.toNat_add, BitVec.toNat_add,
    show (64 : Word).toNat = 64 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem RootLayout.peerChild_toNat {rootAddr : Word} (h : RootLayout rootAddr) (step : Nat) :
    (peerChild rootAddr step).toNat = rootAddr.toNat + 64 + 64 * (1 - step % 2) := by
  have hlt := h.lt2_64
  have hm : step % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold peerChild
  rw [BitVec.toNat_add, BitVec.toNat_add,
    show (64 : Word).toNat = 64 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem RootLayout.rootSpan {rootAddr : Word} (h : RootLayout rootAddr) : Span rootAddr 64 := by
  refine ⟨?_, ?_⟩
  · have := h.mod128; omega
  · have := h.bound; omega

theorem RootLayout.drawSpan {rootAddr : Word} (h : RootLayout rootAddr) (step : Nat) :
    Span (drawChild rootAddr step) 64 := by
  have hm : step % 2 < 2 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_⟩ <;> rw [h.drawChild_toNat]
  · have := h.mod128; omega
  · have := h.bound; omega

theorem RootLayout.peerSpan {rootAddr : Word} (h : RootLayout rootAddr) (step : Nat) :
    Span (peerChild rootAddr step) 64 := by
  have hm : step % 2 < 2 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_⟩ <;> rw [h.peerChild_toNat]
  · have := h.mod128; omega
  · have := h.bound; omega

theorem RootLayout.draw_ne_root {rootAddr : Word} (h : RootLayout rootAddr) (step : Nat) :
    drawChild rootAddr step ≠ rootAddr := by
  intro eq
  have := congrArg BitVec.toNat eq
  rw [h.drawChild_toNat] at this
  omega

theorem RootLayout.peer_ne_root {rootAddr : Word} (h : RootLayout rootAddr) (step : Nat) :
    peerChild rootAddr step ≠ rootAddr := by
  intro eq
  have := congrArg BitVec.toNat eq
  rw [h.peerChild_toNat] at this
  omega

theorem RootLayout.draw_ne_peer {rootAddr : Word} (h : RootLayout rootAddr) (step : Nat) :
    drawChild rootAddr step ≠ peerChild rootAddr step := by
  intro eq
  have := congrArg BitVec.toNat eq
  have hm : step % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [h.drawChild_toNat, h.peerChild_toNat] at this
  omega

theorem RootLayout.drawChild_xor_64 {rootAddr : Word} (h : RootLayout rootAddr) (step : Nat) :
    (drawChild rootAddr step ^^^ (64 : Word)) = peerChild rootAddr step :=
  h.siblingXor (step % 2) (Nat.mod_lt _ (by decide))

end RootAddresses

section Transitions

open TopSeek

/-- Persistent root state at half-step `step`, independent of whether `x4` currently names the root
or a descendant frame. -/
structure RootState (s : MachineState) (rootAddr : Word) (step : Nat) : Prop where
  layout : RootLayout rootAddr
  stepLt : step < 2 ^ 32
  rootReg : s.getReg .x6 = rootAddr
  lazyMode : s.getReg .x7 = 0
  leftPtr : word s rootAddr 16 = rootAddr + 64
  stepVal : (word s rootAddr 24).toNat = step

/-- Fresh root state at half-step `step` (`x4 = rootAddr` and `CUR = 0`). -/
structure RootFresh (s : MachineState) (rootAddr : Word) (step : Nat) : Prop
    extends RootState s rootAddr step where
  atRootReg : s.getReg .x4 = rootAddr
  curZero : word s rootAddr 28 = 0

theorem RootState.stepWord {s : MachineState} {rootAddr : Word} {step : Nat}
    (h : RootState s rootAddr step) :
    word s rootAddr 24 = BitVec.ofNat 64 step := by
  have hlt := h.stepLt
  simp only [Nat.reducePow] at hlt
  apply BitVec.eq_of_toNat_eq
  rw [h.stepVal, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)]

theorem RootState.sideWord {s : MachineState} {rootAddr : Word} {step : Nat}
    (h : RootState s rootAddr step) :
    side (word s rootAddr 24) = BitVec.ofNat 64 (step % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [side, BitVec.toNat_and, h.stepVal, show (1 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt step (by decide)) (by decide))]

theorem RootState.offsetWord {s : MachineState} {rootAddr : Word} {step : Nat}
    (h : RootState s rootAddr step) :
    offset (word s rootAddr 24) = BitVec.ofNat 64 (64 * (step % 2)) := by
  rw [offset, h.sideWord]
  rcases (by omega : step % 2 = 0 ∨ step % 2 = 1) with hs0 | hs1
  · rw [hs0]; decide
  · rw [hs1]; decide

theorem RootState.otherOffsetWord {s : MachineState} {rootAddr : Word} {step : Nat}
    (h : RootState s rootAddr step) :
    (offset (word s rootAddr 24) ^^^ (64 : Word)) = BitVec.ofNat 64 (64 * (1 - step % 2)) := by
  rw [h.offsetWord]
  rcases (by omega : step % 2 = 0 ∨ step % 2 = 1) with hs0 | hs1
  · rw [hs0]; decide
  · rw [hs1]; decide

theorem RootState.displacementWord {s : MachineState} {rootAddr : Word} {step : Nat}
    (h : RootState s rootAddr step) {u : MachineState} (hx13 : u.getReg .x13 = BitVec.ofNat 64 step) :
    displacement u = BitVec.ofNat 64 (32 * (step / 2)) := by
  have hlt := h.stepLt
  simp only [Nat.reducePow] at hlt
  apply BitVec.eq_of_toNat_eq
  unfold displacement
  rw [hx13, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega),
    Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)]
  omega

theorem RootState.of_kept {s t : MachineState} {rootAddr : Word} {step : Nat}
    (h : RootState s rootAddr step) (k : Kept s t) :
    RootState t rootAddr step where
  layout := h.layout
  stepLt := h.stepLt
  rootReg := (k.regs .x6 (by decide)).trans h.rootReg
  lazyMode := (k.regs .x7 (by decide)).trans h.lazyMode
  leftPtr := by rw [word, MachineState.getMem, k.mem]; exact h.leftPtr
  stepVal := by rw [word, MachineState.getMem, k.mem]; exact h.stepVal

/-- 1. **Fresh root descent (`13` steps from `base` to `base`):** when `CUR = 0`, the root frame
descends immediately to `drawChild rootAddr step` with memory and persistent registers unchanged. -/
theorem root_fresh_descend {im : Image} {base rootAddr : Word} {s : MachineState} {step : Nat}
    (c : CapSeekWindow im base) (pc : s.pc = base) (h : RootFresh s rootAddr step) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = base ∧
      t.getReg .x4 = drawChild rootAddr step ∧
      t.getReg .x9 = drawChild rootAddr step ∧
      t.getReg .x8 = peerChild rootAddr step ∧
      t.getReg .x13 = BitVec.ofNat 64 step ∧
      t.getReg .x14 = BitVec.ofNat 64 (step % 2) ∧
      t.getReg .x16 = 0 ∧
      Kept s t ∧ RootState t rootAddr step ∧ word t rootAddr 28 = 0 := by
  let a := out base 0 rootTest.res s
  have pc0 : s.pc = loc base 0 := by rw [loc, Nat.mul_zero, BitVec.add_zero]; exact pc
  have s0 : Steps im s 1 1 a :=
    symRun_reloc rootTest rfl c.atRoot s pc0 trivial
  have apc : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have hroot : root s = true := by
    rw [root, h.atRootReg, h.rootReg, beq_self_eq_true]
  rw [if_pos hroot] at apc
  have ka : Kept s a := kept rfl rfl
  have span : Span (a.getReg .x4) 64 := by
    change Span (s.getReg .x4) 64
    rw [h.atRootReg]; exact h.layout.rootSpan
  let b := out base 6 children.res a
  have cChild := c.joinSlice 0 9 (by decide) rfl
  have s1 : Steps im a 9 9 b :=
    symRun_reloc children rfl (by simpa using cChild) a apc (by
      simp only [Result.obligs, children.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact ⟨span.load 28 (by decide) (by decide), span.load 16 (by decide) (by decide),
        span.1, span.load 24 (by decide) (by decide)⟩)
  have bpc : b.pc = loc base (if live a then 24 else 15) :=
    branch 0x1048 0x1024 rfl (by decide) (by decide)
  have fa (off : Nat) : field a off = word s rootAddr off := by
    change word a (s.getReg .x4) off = _
    rw [h.atRootReg, word, MachineState.getMem, ka.mem]; rfl
  have hlive : live a = false := by rw [live, fa 28, h.curZero]; rfl
  rw [if_neg (by simp [hlive])] at bpc
  have kb : Kept s b := ka.trans (kept rfl rfl)
  let d := out base 15 batchTest.res b
  have cBatch := c.joinSlice 9 1 (by decide) rfl
  have s2 : Steps im b 1 1 d :=
    symRun_reloc batchTest rfl cBatch b bpc trivial
  have dpc : d.pc = loc base (if batch b then 55 else 16) :=
    branch 0x10a0 0x1004 rfl (by decide) (by decide)
  have hbatch : batch b = false := by
    rw [batch, kb.regs .x7 (by decide), h.lazyMode]; rfl
  rw [if_neg (by simp [hbatch])] at dpc
  have kd : Kept s d := kb.trans (kept rfl rfl)
  let t := out base 16 descend.res d
  have cDesc := c.joinSlice 10 2 (by decide) rfl
  have s3 : Steps im d 2 2 t :=
    symRun_reloc descend rfl cDesc d dpc trivial
  have tpc : t.pc = base := by
    have hd : t.pc = loc base 0 := dest (x := 0xfc0) rfl (by decide)
    rwa [loc, Nat.mul_zero, BitVec.add_zero] at hd
  have kt : Kept s t := kd.trans (kept rfl rfl)
  have hdraw : draw a = drawChild rootAddr step := by
    rw [draw, fa 16, fa 24, h.leftPtr, h.offsetWord]; rfl
  have hother : other a = peerChild rootAddr step := by
    rw [other, fa 16, fa 24, h.leftPtr, h.otherOffsetWord]; rfl
  refine ⟨t, ((s0.trans s1).trans s2).trans s3, tpc, ?_, ?_, ?_, ?_, ?_, ?_,
    kt, h.toRootState.of_kept kt, ?_⟩
  · change draw a = _; exact hdraw
  · change draw a = _; exact hdraw
  · change other a = _; exact hother
  · change field a 24 = _; rw [fa 24, h.stepWord]
  · change side (field a 24) = _; rw [fa 24, h.sideWord]
  · change field a 28 = _; rw [fa 28, h.curZero]
  · rw [word, MachineState.getMem, kt.mem]; exact h.curZero

/-- 2. **Direct-child return into fresh root bucket scan (`15` steps from `loc base 18` to
`loc base 38`):** restores `RootFresh w rootAddr step` at `callPC` (`loc base 38`) with `CUR = 0`,
`x13 = step`, `x8 = peerChild`, `x9 = drawChild`, and `x20` pointing to record `step / 2` of
`drawChild`. -/
theorem child_return_fresh_scan {im : Image} {base rootAddr : Word} {u : MachineState} {step : Nat}
    (c : CapSeekWindow im base) (pc : u.pc = loc base 18)
    (h : RootState u rootAddr step)
    (curZero : word u rootAddr 28 = 0)
    (atChild : u.getReg .x4 = drawChild rootAddr step)
    (parentLink : word u (drawChild rootAddr step) 20 = rootAddr) :
    ∃ w, Steps im u 15 15 w ∧ w.pc = loc base 38 ∧
      RootFresh w rootAddr step ∧
      w.getReg .x9 = drawChild rootAddr step ∧
      w.getReg .x8 = peerChild rootAddr step ∧
      w.getReg .x13 = BitVec.ofNat 64 step ∧
      w.getReg .x14 = BitVec.ofNat 64 (step % 2) ∧
      w.getReg .x16 = first u (peerChild rootAddr step) ∧
      w.getReg .x20 = first u (drawChild rootAddr step) + BitVec.ofNat 64 (32 * (step / 2)) ∧
      Kept u w := by
  have childSpan : Span (u.getReg .x4) 64 := by
    rw [atChild]; exact h.layout.drawSpan step
  have parField : field u 20 = rootAddr := by
    rw [field, atChild, parentLink]
  have parSpan : Span (field u 20) 64 := by
    rw [parField]; exact h.layout.rootSpan
  have sibEq : (u.getReg .x4 ^^^ (64 : Word)) = peerChild rootAddr step := by
    rw [atChild, h.layout.drawChild_xor_64]
  have sibSpan : Span (u.getReg .x4 ^^^ (64 : Word)) 64 := by
    rw [sibEq]; exact h.layout.peerSpan step
  let a := out base 18 parent.res u
  have cPar := c.joinSlice 12 6 (by decide) rfl
  have s1 : Steps im u 6 6 a :=
    symRun_reloc parent rfl cPar u pc (by
      simp only [Result.obligs, parent.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact ⟨sibSpan.1, sibSpan.load 0 (by decide) (by decide),
        parSpan.1, parSpan.load 24 (by decide) (by decide),
        childSpan.1, childSpan.load 20 (by decide) (by decide)⟩)
  have apc : a.pc = loc base 24 := dest (x := 0x1018) rfl (by decide)
  have ka : Kept u a := kept rfl rfl
  have ax4 : a.getReg .x4 = rootAddr := parField
  have ax9 : a.getReg .x9 = drawChild rootAddr step := atChild
  have ax8 : a.getReg .x8 = peerChild rootAddr step := sibEq
  have ax13 : a.getReg .x13 = BitVec.ofNat 64 step := by
    change word u (field u 20) 24 = _
    rw [parField, h.stepWord]
  have ax14 : a.getReg .x14 = BitVec.ofNat 64 (step % 2) := by
    change side (word u (field u 20) 24) = _
    rw [parField, h.sideWord]
  have ax16 : a.getReg .x16 = first u (peerChild rootAddr step) := by
    change first u (u.getReg .x4 ^^^ 64) = _
    rw [sibEq]
  have ax7 : a.getReg .x7 = 0 := (ka.regs .x7 (by decide)).trans h.lazyMode
  have pSpanA : Span (a.getReg .x8) 64 := by rw [ax8]; exact h.layout.peerSpan step
  have dSpanA : Span (a.getReg .x9) 64 := by rw [ax9]; exact h.layout.drawSpan step
  let w := out base 24 starts.res a
  have cStarts := c.joinSlice 18 9 (by decide) rfl
  have s2 : Steps im a 9 9 w :=
    symRun_reloc starts rfl cStarts a apc (by
      simp only [Result.obligs, starts.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact ⟨pSpanA.1, pSpanA.load 0 (by decide) (by decide),
        dSpanA.1, dSpanA.load 0 (by decide) (by decide)⟩)
  have wpc0 : w.pc = loc base (if a.getReg .x7 == 0 then 38 else 33) :=
    branch 0x1038 0x1024 rfl (by decide) (by decide)
  rw [if_pos (beq_iff_eq.mpr ax7)] at wpc0
  have kw : Kept u w := ka.trans (kept rfl rfl)
  have wx20 : w.getReg .x20 =
      first u (drawChild rootAddr step) + BitVec.ofNat 64 (32 * (step / 2)) := by
    change current a = _
    rw [current, startAt, ax9, first, MachineState.getMem, ka.mem,
      h.displacementWord ax13]; rfl
  refine ⟨w, s1.trans s2, wpc0,
    ⟨h.of_kept kw, ax4, by rw [word, MachineState.getMem, kw.mem]; exact curZero⟩,
    ax9, ax8, ax13, ax14, ax16, wx20, kw⟩

/-- 3. **Resumed root reload (`19` steps from `base` to `loc base 38` when `CUR ≠ 0`):** reloads
`x8 = peerChild`, `x9 = drawChild`, `x13 = step`, `x14 = step % 2`, and `x20` at record `step / 2`,
establishing the same `x13 = step` precondition at `loc base 38` needed if the bucket drains. -/
theorem reload_resumed_with_step {im : Image} {base rootAddr : Word} {s : MachineState} {step : Nat}
    (c : CapSeekWindow im base) (pc : s.pc = base)
    (h : RootState s rootAddr step)
    (atRoot : s.getReg .x4 = rootAddr)
    (curNz : word s rootAddr 28 ≠ 0) :
    ∃ w, Steps im s 19 19 w ∧ w.pc = loc base 38 ∧
      RootState w rootAddr step ∧
      w.getReg .x4 = rootAddr ∧
      w.getReg .x9 = drawChild rootAddr step ∧
      w.getReg .x8 = peerChild rootAddr step ∧
      w.getReg .x13 = BitVec.ofNat 64 step ∧
      w.getReg .x14 = BitVec.ofNat 64 (step % 2) ∧
      w.getReg .x20 = first s (drawChild rootAddr step) + BitVec.ofNat 64 (32 * (step / 2)) ∧
      Kept s w := by
  let a := out base 0 rootTest.res s
  have pc0 : s.pc = loc base 0 := by rw [loc, Nat.mul_zero, BitVec.add_zero]; exact pc
  have s0 : Steps im s 1 1 a :=
    symRun_reloc rootTest rfl c.atRoot s pc0 trivial
  have apc : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have hroot : root s = true := by
    rw [root, atRoot, h.rootReg, beq_self_eq_true]
  rw [if_pos hroot] at apc
  have ka : Kept s a := kept rfl rfl
  have span : Span (a.getReg .x4) 64 := by
    change Span (s.getReg .x4) 64
    rw [atRoot]; exact h.layout.rootSpan
  let b := out base 6 children.res a
  have cChild := c.joinSlice 0 9 (by decide) rfl
  have s1 : Steps im a 9 9 b :=
    symRun_reloc children rfl (by simpa using cChild) a apc (by
      simp only [Result.obligs, children.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact ⟨span.load 28 (by decide) (by decide), span.load 16 (by decide) (by decide),
        span.1, span.load 24 (by decide) (by decide)⟩)
  have bpc : b.pc = loc base (if live a then 24 else 15) :=
    branch 0x1048 0x1024 rfl (by decide) (by decide)
  have fa (off : Nat) : field a off = word s rootAddr off := by
    change word a (s.getReg .x4) off = _
    rw [atRoot, word, MachineState.getMem, ka.mem]; rfl
  have hlive : live a = true := by
    rw [live, fa 28]; exact bne_iff_ne.mpr curNz
  rw [if_pos hlive] at bpc
  have kb : Kept s b := ka.trans (kept rfl rfl)
  have bx4 : b.getReg .x4 = rootAddr := atRoot
  have bx9 : b.getReg .x9 = drawChild rootAddr step := by
    change draw a = _
    rw [draw, fa 16, fa 24, h.leftPtr, h.offsetWord]; rfl
  have bx8 : b.getReg .x8 = peerChild rootAddr step := by
    change other a = _
    rw [other, fa 16, fa 24, h.leftPtr, h.otherOffsetWord]; rfl
  have bx13 : b.getReg .x13 = BitVec.ofNat 64 step := by
    change field a 24 = _
    rw [fa 24, h.stepWord]
  have bx14 : b.getReg .x14 = BitVec.ofNat 64 (step % 2) := by
    change side (field a 24) = _
    rw [fa 24, h.sideWord]
  have bx7 : b.getReg .x7 = 0 := (kb.regs .x7 (by decide)).trans h.lazyMode
  have pSpanB : Span (b.getReg .x8) 64 := by rw [bx8]; exact h.layout.peerSpan step
  have dSpanB : Span (b.getReg .x9) 64 := by rw [bx9]; exact h.layout.drawSpan step
  let w := out base 24 starts.res b
  have cStarts := c.joinSlice 18 9 (by decide) rfl
  have s2 : Steps im b 9 9 w :=
    symRun_reloc starts rfl cStarts b bpc (by
      simp only [Result.obligs, starts.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact ⟨pSpanB.1, pSpanB.load 0 (by decide) (by decide),
        dSpanB.1, dSpanB.load 0 (by decide) (by decide)⟩)
  have wpc0 : w.pc = loc base (if b.getReg .x7 == 0 then 38 else 33) :=
    branch 0x1038 0x1024 rfl (by decide) (by decide)
  rw [if_pos (beq_iff_eq.mpr bx7)] at wpc0
  have kw : Kept s w := kb.trans (kept rfl rfl)
  have wx20 : w.getReg .x20 =
      first s (drawChild rootAddr step) + BitVec.ofNat 64 (32 * (step / 2)) := by
    change current b = _
    rw [current, startAt, bx9, first, MachineState.getMem, kb.mem,
      h.displacementWord bx13]; rfl
  exact ⟨w, (s0.trans s1).trans s2, wpc0, h.of_kept kw, bx4, bx9, bx8, bx13, bx14, wx20, kw⟩

/-- 4. **Bucket-exhaustion half-step advance (`4` steps from `loc base 51` back to `base`):**
increments `STEP` to `step + 1`, clears `CUR := 0` (`RootFresh t rootAddr (step + 1)`), preserves
every root header word at offsets `{0, 4, 8, 12, 16, 20}`, and leaves every doubleword
`a ≠ rootAddr + 24` in memory completely untouched. -/
theorem advance_half_step {im : Image} {base rootAddr : Word} {s : MachineState} {step : Nat}
    (c : CapSeekWindow im base) (pc : s.pc = loc base 51)
    (h : RootState s rootAddr step)
    (atRoot : s.getReg .x4 = rootAddr)
    (regStep : s.getReg .x13 = BitVec.ofNat 64 step)
    (stepNextLt : step + 1 < 2 ^ 32) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = base ∧
      RootFresh t rootAddr (step + 1) ∧
      t.getReg .x13 = BitVec.ofNat 64 (step + 1) ∧
      RegsPreserved scratch s t ∧
      (∀ off ∈ [0, 4, 8, 12, 16, 20], word t rootAddr off = word s rootAddr off) ∧
      (∀ a, a ≠ rootAddr + 24 → t.getMem a = s.getMem a) := by
  have span : Span (s.getReg .x4) 64 := by rw [atRoot]; exact h.layout.rootSpan
  let t := out base 51 increment.res s
  have run : Steps im s 4 4 t :=
    symRun_reloc increment rfl c.atAdv s pc (by
      simp only [Result.obligs, increment.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact ⟨span.load 28 (by decide) (by decide), span.1, span.load 24 (by decide) (by decide)⟩)
  have tpc : t.pc = base := by
    have hd : t.pc = loc base 0 := dest (x := 0xf34) rfl (by decide)
    rwa [loc, Nat.mul_zero, BitVec.add_zero] at hd
  have hregs : RegsPreserved scratch s t :=
    SymState.regsPreserved (st := increment.res.st) (by decide) s _
  have hmem_all (a : Word) : t.getMem a =
      if a = stateAddr s then incWord s else s.getMem a := rfl
  have hst : stateAddr s = rootAddr + 24 := by
    unfold stateAddr; rw [atRoot]
  have hkeep : ∀ a, a ≠ rootAddr + 24 → t.getMem a = s.getMem a := by
    intro a hne
    rw [hmem_all, hst, if_neg hne]
  have hstored : t.getMem (rootAddr + 24) = incWord s := by
    rw [hmem_all, hst, if_pos rfl]
  have hlt64 : rootAddr.toNat + 64 < 18446744073709551616 := by
    have := h.layout.lt2_64; simp only [Nat.reducePow] at this; omega
  have hne_off (d : Word) (hd : d.toNat < 24) : rootAddr + d ≠ rootAddr + 24 := by
    intro eq
    have he := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add, BitVec.toNat_add, show (24 : Word).toNat = 24 from rfl] at he
    simp only [Nat.reducePow] at he
    omega
  have hoff_ne : ∀ off ∈ [0, 4, 8, 12, 16, 20],
      rootAddr + alignToDword (BitVec.ofNat 64 off) ≠ rootAddr + 24 := by
    intro off hoff
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hne_off _ (by decide)
  have hwords_keep : ∀ off ∈ [0, 4, 8, 12, 16, 20],
      word t rootAddr off = word s rootAddr off := by
    intro off hoff
    unfold word
    rw [hkeep _ (hoff_ne off hoff)]
  have hstep1_bv : s.getReg .x13 + 1 = BitVec.ofNat 64 (step + 1) := by
    have hsn := stepNextLt
    simp only [Nat.reducePow] at hsn
    apply BitVec.eq_of_toNat_eq
    rw [regStep, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : Word).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega),
      Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega),
      Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)]
  have hstep_new : (word t rootAddr 24).toNat = step + 1 := by
    have hsn := stepNextLt
    simp only [Nat.reducePow] at hsn
    unfold word
    rw [show alignToDword (BitVec.ofNat 64 24) = (24 : Word) from rfl,
      show byteOffset (BitVec.ofNat 64 24) / 4 = 0 from rfl,
      hstored, incWord,
      (extractWord32_replaceWord32_other _ _).2,
      (extractWord32_replaceWord32_same _ _).1,
      hstep1_bv, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
      BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega),
      Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)]
  have hcur_new : word t rootAddr 28 = 0 := by
    unfold word
    rw [show alignToDword (BitVec.ofNat 64 28) = (24 : Word) from rfl,
      show byteOffset (BitVec.ofNat 64 28) / 4 = 1 from rfl,
      hstored, incWord, (extractWord32_replaceWord32_same _ _).2]
    rfl
  have tx4 : t.getReg .x4 = rootAddr := atRoot
  have tx13 : t.getReg .x13 = BitVec.ofNat 64 (step + 1) := by
    change s.getReg .x13 + 1 = _
    exact hstep1_bv
  have hfresh : RootFresh t rootAddr (step + 1) := {
    layout := h.layout
    stepLt := stepNextLt
    rootReg := (hregs .x6 (by decide)).trans h.rootReg
    lazyMode := (hregs .x7 (by decide)).trans h.lazyMode
    leftPtr := (hwords_keep 16 (by decide)).trans h.leftPtr
    stepVal := hstep_new
    atRootReg := tx4
    curZero := hcur_new
  }
  exact ⟨t, run, tpc, hfresh, tx13, hregs, hwords_keep, hkeep⟩

end Transitions

section DescendantFreeze

open TopSeek

/-- Sibling-freeze and root-freeze contract for a descendant execution inside
`drawChild rootAddr step` from the post-descent state `t` to the child-return state `u` at
`loc base 18`. -/
structure DescendantFrozen (rootAddr : Word) (step : Nat) (peerProtected : Word → Prop)
    (s u : MachineState) : Prop where
  rootWords : ∀ off ∈ [0, 4, 8, 12, 16, 20, 24, 28],
    word u rootAddr off = word s rootAddr off
  peerWords : ∀ off ∈ [0, 4, 8, 12, 16, 20, 24, 28],
    word u (peerChild rootAddr step) off = word s (peerChild rootAddr step) off
  drawStatic : ∀ off ∈ [0, 8, 16, 20],
    word u (drawChild rootAddr step) off = word s (drawChild rootAddr step) off
  earlierRecords : ∀ i < step / 2, ∀ off ∈ [0, 8, 16, 24],
    u.getMem (first s (drawChild rootAddr step) + BitVec.ofNat 64 (32 * i + off)) =
      s.getMem (first s (drawChild rootAddr step) + BitVec.ofNat 64 (32 * i + off))
  peerMem : ∀ a : Word, peerProtected a → u.getMem a = s.getMem a
  persistentRegs : u.getReg .x6 = s.getReg .x6 ∧ u.getReg .x7 = s.getReg .x7 ∧
    u.getReg .x26 = s.getReg .x26

theorem DescendantFrozen.of_kept_trans {rootAddr : Word} {step : Nat}
    {peerProtected : Word → Prop} {s t u : MachineState}
    (k : Kept s t) (f : DescendantFrozen rootAddr step peerProtected t u) :
    DescendantFrozen rootAddr step peerProtected s u where
  rootWords off hoff := (f.rootWords off hoff).trans
    (by rw [word, MachineState.getMem, k.mem]; rfl)
  peerWords off hoff := (f.peerWords off hoff).trans
    (by rw [word, MachineState.getMem, k.mem]; rfl)
  drawStatic off hoff := (f.drawStatic off hoff).trans
    (by rw [word, MachineState.getMem, k.mem]; rfl)
  earlierRecords i hi off hoff := by
    have hfirst : first t (drawChild rootAddr step) = first s (drawChild rootAddr step) := by
      rw [first, MachineState.getMem, k.mem]; rfl
    rw [← hfirst, f.earlierRecords i hi off hoff, hfirst, MachineState.getMem, k.mem]; rfl
  peerMem a ha := (f.peerMem a ha).trans (by rw [MachineState.getMem, k.mem]; rfl)
  persistentRegs := ⟨f.persistentRegs.1.trans (k.regs .x6 (by decide)),
    f.persistentRegs.2.1.trans (k.regs .x7 (by decide)),
    f.persistentRegs.2.2.trans (k.regs .x26 (by decide))⟩

theorem DescendantFrozen.rootState {rootAddr : Word} {step : Nat}
    {peerProtected : Word → Prop} {s u : MachineState}
    (h : RootState s rootAddr step)
    (f : DescendantFrozen rootAddr step peerProtected s u) :
    RootState u rootAddr step where
  layout := h.layout
  stepLt := h.stepLt
  rootReg := f.persistentRegs.1.trans h.rootReg
  lazyMode := f.persistentRegs.2.1.trans h.lazyMode
  leftPtr := (f.rootWords 16 (by decide)).trans h.leftPtr
  stepVal := by rw [f.rootWords 24 (by decide)]; exact h.stepVal

theorem DescendantFrozen.curZero {rootAddr : Word} {step : Nat}
    {peerProtected : Word → Prop} {s u : MachineState}
    (h : RootFresh s rootAddr step)
    (f : DescendantFrozen rootAddr step peerProtected s u) :
    word u rootAddr 28 = 0 :=
  (f.rootWords 28 (by decide)).trans h.curZero

theorem DescendantFrozen.peerFields {rootAddr : Word} {step : Nat}
    {peerProtected : Word → Prop} {s u : MachineState}
    (f : DescendantFrozen rootAddr step peerProtected s u) :
    first u (peerChild rootAddr step) = first s (peerChild rootAddr step) ∧
      word u (peerChild rootAddr step) 8 = word s (peerChild rootAddr step) 8 :=
  ⟨by rw [first_eq, first_eq]; exact f.peerWords 0 (by decide),
   f.peerWords 8 (by decide)⟩

theorem DescendantFrozen.drawStart {rootAddr : Word} {step : Nat}
    {peerProtected : Word → Prop} {s u : MachineState}
    (f : DescendantFrozen rootAddr step peerProtected s u) :
    first u (drawChild rootAddr step) = first s (drawChild rootAddr step) := by
  rw [first_eq, first_eq]; exact f.drawStatic 0 (by decide)

theorem DescendantFrozen.earlierRecord {rootAddr : Word} {step : Nat}
    {peerProtected : Word → Prop} {s u : MachineState}
    (f : DescendantFrozen rootAddr step peerProtected s u)
    {i : Nat} (hi : i < step / 2) {off : Nat} (hoff : off ∈ [0, 8, 16, 24]) :
    u.getMem (first u (drawChild rootAddr step) + BitVec.ofNat 64 (32 * i + off)) =
      s.getMem (first s (drawChild rootAddr step) + BitVec.ofNat 64 (32 * i + off)) := by
  rw [f.drawStart]
  exact f.earlierRecords i hi off hoff

/-- End-to-end fresh draw cycle (`base → child subtree → loc base 38 = callPC`):
combines `root_fresh_descend` (`13` steps), a frozen descendant subtree run producing record
`step / 2` of `drawChild` at `loc base 18`, and `child_return_fresh_scan` (`15` steps) into a
single transition to `callPC` (`loc base 38`) in `RootFresh w rootAddr step` with `x20` addressing
the newly emitted record, `x13 = step`, `x26` preserved (no veto), and all peer-protected memory
and peer-child frame fields (`START` and `LIMIT`) preserved from `s` to `w`. -/
theorem fresh_draw_cycle {im : Image} {base rootAddr : Word} {s : MachineState} {step : Nat}
    {peerProtected : Word → Prop}
    (c : CapSeekWindow im base) (pc : s.pc = base)
    (h : RootFresh s rootAddr step)
    (parentInit : word s (drawChild rootAddr step) 20 = rootAddr)
    {Run : MachineState → MachineState → Nat → Prop}
    (liftSteps : ∀ {a b : MachineState} {n : Nat}, Steps im a n n b → Run a b n)
    (transRun : ∀ {a b d : MachineState} {m n : Nat}, Run a b m → Run b d n → Run a d (m + n))
    (childSubtree : ∀ t : MachineState,
      t.pc = base → t.getReg .x4 = drawChild rootAddr step → Kept s t →
      ∃ u k, Run t u k ∧ u.pc = loc base 18 ∧
        u.getReg .x4 = drawChild rootAddr step ∧
        DescendantFrozen rootAddr step peerProtected t u) :
    ∃ w k, Run s w (13 + k + 15) ∧ w.pc = loc base 38 ∧
      RootFresh w rootAddr step ∧
      w.getReg .x9 = drawChild rootAddr step ∧
      w.getReg .x8 = peerChild rootAddr step ∧
      w.getReg .x13 = BitVec.ofNat 64 step ∧
      w.getReg .x14 = BitVec.ofNat 64 (step % 2) ∧
      w.getReg .x16 = first s (peerChild rootAddr step) ∧
      w.getReg .x20 = first s (drawChild rootAddr step) + BitVec.ofNat 64 (32 * (step / 2)) ∧
      w.getReg .x26 = s.getReg .x26 ∧
      word w (peerChild rootAddr step) 8 = word s (peerChild rootAddr step) 8 ∧
      (∀ a, peerProtected a → w.getMem a = s.getMem a) := by
  obtain ⟨t, st1, tpc, tx4, _, _, _, _, _, kt, _, _⟩ := root_fresh_descend c pc h
  obtain ⟨u, k, rSub, upc, ux4, ftu⟩ := childSubtree t tpc tx4 kt
  have fsu : DescendantFrozen rootAddr step peerProtected s u := .of_kept_trans kt ftu
  have parU : word u (drawChild rootAddr step) 20 = rootAddr :=
    (fsu.drawStatic 20 (by decide)).trans parentInit
  obtain ⟨w, st3, wpc, hfw, wx9, wx8, wx13, wx14, wx16, wx20, kuw⟩ :=
    child_return_fresh_scan c upc (fsu.rootState h.toRootState) (fsu.curZero h) ux4 parU
  refine ⟨w, k, transRun (transRun (liftSteps st1) rSub) (liftSteps st3),
    wpc, hfw, wx9, wx8, wx13, wx14, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wx16, fsu.peerFields.1]
  · rw [wx20, fsu.drawStart]
  · exact (kuw.regs .x26 (by decide)).trans fsu.persistentRegs.2.2
  · rw [word, MachineState.getMem, kuw.mem]
    exact fsu.peerFields.2
  · intro a ha
    rw [MachineState.getMem, kuw.mem]
    exact fsu.peerMem a ha

end DescendantFreeze

#print axioms InSubtree.le
#print axioms inSubtree_iff_parent
#print axioms subtree_two_three_disjoint
#print axioms subtree_two_or_three
#print axioms parent_eq_one_iff
#print axioms CapSeekWindow.of_shared
#print axioms CapSeekWindow.of_front_adv
#print axioms lower_root_valid
#print axioms owner_root_valid
#print axioms RootLayout.drawChild_xor_64
#print axioms root_fresh_descend
#print axioms child_return_fresh_scan
#print axioms reload_resumed_with_step
#print axioms advance_half_step
#print axioms DescendantFrozen.rootState
#print axioms DescendantFrozen.peerFields
#print axioms DescendantFrozen.earlierRecord
#print axioms fresh_draw_cycle

end Alias29.U2752.LogHeads.FreshDraw
