import DivideBody

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the whole `repeatWhile 7 16 31` loop of the image's `divide`
(VerifierImageCode 112-119), D4 of the divide list, against `DivideMem.runDiv`.
Statement first: `loop_run`: if `CodeAt im pc0 loopCode` (the eight body words and the
`bgeu x16,x31,-32` word, `loopCode_image`: it is `(Verifier.divide.drop 4).take 9`),
`0 < d <= 2^28`, `base % 4 = 0`, `4 <= base`, `base + 4 m < 2^64`, `r < d`, the state is at `pc0`
with `x15 = d`, `x16 = addrOf base m`, `x17 = r`, `x31 = addrOf base 0` and all words
`addrOf base j`, `j <= m`, are accessible, then there are `c, u` with `Steps im s (9 (m+1)) c u`,
`u.pc = pc0 + 36`, `x16 = addrOf base 0 - 4`, `x17 = ofNat (runDiv d base s (m+1) r).2`,
`x26 = s.x26 ||| orQ d base s (m+1) r` (the OR of the quotient limbs), the aligned 32-bit words
of `u` are those of `(runDiv d base s (m+1) r).1`, and all registers other than
`x16, x17, x18, x26` are unchanged. `runDiv_congr` says `runDiv`, `orQ` depend on the state
only through its aligned 32-bit words.
The hypotheses are jointly satisfiable: `d = 131`, `base = 0x6000`, `m = 2`, `r = 0`, the three
limbs readable. -/

namespace Alias29.U2752.DivideLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem Alias29.U2752.ImageUnpack Alias29.U2752.DivideMem
open Alias29.U2752.DivideBody
set_option autoImplicit false
set_option maxRecDepth 8000

open Alias29.U2752.Verifier in
def loopCode : List (BitVec 32) :=
  [reg 3 18 6 16 0, shl 17 17 32, bor 17 17 18, divu 18 17 15, remu 17 17 15,
   store 2 18 16 0, bor 26 26 18, addi 16 16 (-4), branch 7 16 31 (-8)]

open Alias29.U2752.Verifier in
theorem loopCode_def : loopCode = divideBody ++ [branch 7 16 31 (-8)] := rfl

theorem loopCode_image : loopCode = (Alias29.U2752.Verifier.divide.drop 4).take 9 := by rfl

theorem codeAt_left {im : Image} {pc : Word} {a b : List (BitVec 32)}
    (h : CodeAt im pc (a ++ b)) : CodeAt im pc a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, (List.prefix_append a b).trans h4⟩
  simp only [List.length_append] at h3
  omega

def brStep (s : MachineState) : MachineState := execInstrBr s (.BGEU .x16 .x31 0x1fe0#13)

theorem brStep_reg (s : MachineState) (i : Reg) : (brStep s).getReg i = s.getReg i := by
  unfold brStep
  simp only [execInstrBr]
  split_ifs <;> simp only [MachineState.getReg_setPC]

theorem brStep_word (s : MachineState) (a : Word) : (brStep s).getWord32 a = s.getWord32 a := by
  rw [getWord32_eq, getWord32_eq]
  unfold brStep
  simp only [execInstrBr]
  split_ifs <;> simp only [MachineState.getMem_setPC]

theorem brStep_pc_taken (t : MachineState) (p : Word) (htp : t.pc = p + 32#64)
    (hge : ¬ (t.getReg .x16).toNat < (t.getReg .x31).toNat) : (brStep t).pc = p := by
  have e : (brStep t).pc = t.pc + signExtend13 0x1fe0#13 := by
    unfold brStep
    rw [execInstrBr, BitVec.ult_eq_decide, if_pos (by simp [hge])]
    rfl
  have sx : signExtend13 0x1fe0#13 = -32#64 := by decide
  have z : (32#64) + (-32#64) = (0#64) := by decide
  rw [e, sx, htp, BitVec.add_assoc, z]
  first | exact BitVec.add_zero p | simp

theorem brStep_pc_exit (t : MachineState) (p : Word) (htp : t.pc = p + 32#64)
    (hlt : (t.getReg .x16).toNat < (t.getReg .x31).toNat) : (brStep t).pc = p + 36#64 := by
  have e : (brStep t).pc = t.pc + 4#64 := by
    unfold brStep
    rw [execInstrBr, BitVec.ult_eq_decide, if_neg (by simp [hlt])]
    rfl
  rw [e, htp, BitVec.add_assoc]
  rfl

theorem sub4_toNat (base m : Nat) (hk : base + 4 * m < 2 ^ 64) (h4 : 4 ≤ base + 4 * m) :
    (addrOf base m - 4#64).toNat = base + 4 * m - 4 := by
  have h4' : (4#64).toNat = 4 := rfl
  rw [BitVec.toNat_sub, addr_toNat base m hk, h4']
  omega

theorem addr_pred (base j : Nat) (hk : base + 4 * (j + 1) < 2 ^ 64) :
    addrOf base (j + 1) - 4#64 = addrOf base j := by
  apply BitVec.eq_of_toNat_eq
  rw [sub4_toNat base (j + 1) hk (by omega), addr_toNat base j (by omega)]
  omega

def orQ (d base : Nat) : MachineState → Nat → Nat → BitVec 64
  | _, 0, _ => 0
  | s, k + 1, r =>
    BitVec.ofNat 64 ((r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat) / d) |||
      orQ d base (divStep d base s k r).1 k (divStep d base s k r).2

theorem orQ_zero (d base : Nat) (s : MachineState) (r : Nat) : orQ d base s 0 r = 0 := rfl

theorem orQ_succ (d base : Nat) (s : MachineState) (k r : Nat) :
    orQ d base s (k + 1) r =
      BitVec.ofNat 64 ((r * 2 ^ 32 + (s.getWord32 (addrOf base k)).toNat) / d) |||
        orQ d base (divStep d base s k r).1 k (divStep d base s k r).2 := rfl

def WEq (s s' : MachineState) : Prop :=
  ∀ a : Word, a.toNat % 4 = 0 → s.getWord32 a = s'.getWord32 a

theorem divStep_W (d base k r : Nat) (hb : base % 4 = 0) (hk : base + 4 * k < 2 ^ 64)
    {s s' : MachineState} (h : WEq s s') :
    (divStep d base s k r).2 = (divStep d base s' k r).2 ∧
      WEq (divStep d base s k r).1 (divStep d base s' k r).1 := by
  have hA : (addrOf base k).toNat % 4 = 0 := addr_mod4 base k hb hk
  have hl := h _ hA
  refine ⟨by rw [divStep_snd, divStep_snd, hl], ?_⟩
  intro a ha
  rw [divStep_fst, divStep_fst, hl]
  by_cases he : a = addrOf base k
  · subst he
    rw [getWord32_setWord32_same, getWord32_setWord32_same]
  · rw [getWord32_setWord32_ne _ _ _ _ hA ha (Ne.symm he),
      getWord32_setWord32_ne _ _ _ _ hA ha (Ne.symm he)]
    exact h a ha

theorem runDiv_congr (d base : Nat) (hb : base % 4 = 0) :
    ∀ k s s' r, base + 4 * k < 2 ^ 64 → WEq s s' →
      (runDiv d base s k r).2 = (runDiv d base s' k r).2 ∧
      orQ d base s k r = orQ d base s' k r ∧
      WEq (runDiv d base s k r).1 (runDiv d base s' k r).1 := by
  intro k
  induction k with
  | zero =>
    intro s s' r _ h
    refine ⟨by rw [runDiv_zero, runDiv_zero], by rw [orQ_zero, orQ_zero], ?_⟩
    rw [runDiv_zero, runDiv_zero]
    exact h
  | succ k ih =>
    intro s s' r hk h
    have hA : (addrOf base k).toNat % 4 = 0 := addr_mod4 base k hb (by omega)
    have hl := h _ hA
    obtain ⟨h2, hW⟩ := divStep_W d base k r hb (by omega) h
    obtain ⟨i1, i2, i3⟩ := ih (divStep d base s k r).1 (divStep d base s' k r).1
      (divStep d base s k r).2 (by omega) hW
    refine ⟨?_, ?_, ?_⟩
    · rw [runDiv_succ, runDiv_succ, ← h2]
      exact i1
    · rw [orQ_succ, orQ_succ, ← h2, hl, i2]
    · rw [runDiv_succ, runDiv_succ, ← h2]
      exact i3

theorem loopIter {im : Image} {pc0 : Word} (hc : CodeAt im pc0 loopCode) {s : MachineState}
    (hpc : s.pc = pc0) (d base m r : Nat) (hd0 : 0 < d) (hd : d ≤ 2 ^ 28) (hr : r < d)
    (hb : base % 4 = 0) (hb4 : 4 ≤ base) (hk : base + 4 * m < 2 ^ 64)
    (x15 : s.getReg .x15 = BitVec.ofNat 64 d) (x16 : s.getReg .x16 = addrOf base m)
    (x17 : s.getReg .x17 = BitVec.ofNat 64 r) (x31 : s.getReg .x31 = addrOf base 0)
    (valid : accessValid (addrOf base m) 4 = true) :
    ∃ c, Steps im s 9 c (brStep (bodyEnd s)) ∧
      (brStep (bodyEnd s)).getReg .x16 = addrOf base m - 4#64 ∧
      (brStep (bodyEnd s)).getReg .x17 = BitVec.ofNat 64 (divStep d base s m r).2 ∧
      (brStep (bodyEnd s)).getReg .x26 = s.getReg .x26 |||
        BitVec.ofNat 64 ((r * 2 ^ 32 + (s.getWord32 (addrOf base m)).toNat) / d) ∧
      (∀ a, (brStep (bodyEnd s)).getWord32 a = ((divStep d base s m r).1).getWord32 a) ∧
      (∀ i, i ≠ .x16 → i ≠ .x17 → i ≠ .x18 → i ≠ .x26 →
        (brStep (bodyEnd s)).getReg i = s.getReg i) ∧
      (1 ≤ m → (brStep (bodyEnd s)).pc = pc0) ∧
      (m = 0 → (brStep (bodyEnd s)).pc = pc0 + 36#64) := by
  have hcb : CodeAt im s.pc divideBody := by
    rw [hpc]
    have h' : CodeAt im pc0 (divideBody ++ [Alias29.U2752.Verifier.branch 7 16 31 (-8)]) := by
      rw [← loopCode_def]; exact hc
    exact codeAt_left h'
  obtain ⟨c1, hs1, hpc1, h16, h17, h18, h26, hmem, hoth⟩ :=
    body_step hcb d base m r hd0 hd hr hb hk x15 x16 x17 valid
  have hf : fetch im (bodyEnd s) = some (.base (.BGEU .x16 .x31 0x1fe0#13)) := by
    have h8 : CodeAt im (pc0 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4)
        [Alias29.U2752.Verifier.branch 7 16 31 (-8)] :=
      hc.tail.tail.tail.tail.tail.tail.tail.tail
    exact (h8.fetch (bodyEnd s)
      (by rw [hpc1, hpc]; simp only [BitVec.add_assoc]; rfl)).trans rfl
  have hstep : ordinaryStep (bodyEnd s) (.base (.BGEU .x16 .x31 0x1fe0#13)) =
      some (brStep (bodyEnd s)) := by
    change some (execInstrBr (bodyEnd s) (.BGEU .x16 .x31 0x1fe0#13)) = some (brStep (bodyEnd s))
    rfl
  have hsteps := Steps.trans hs1 (Steps.step hf hstep (Steps.refl _))
  have hpe : (bodyEnd s).pc = pc0 + 32#64 := by rw [hpc1, hpc]
  have hx31 : ((bodyEnd s).getReg .x31).toNat = base := by
    have := addr_toNat base 0 (by omega)
    rw [hoth .x31 (by decide) (by decide) (by decide) (by decide), x31]
    omega
  refine ⟨_, hsteps, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [brStep_reg]; exact h16
  · rw [brStep_reg]; exact h17
  · rw [brStep_reg, h26]
  · intro a; rw [brStep_word]; exact hmem a
  · intro i i1 i2 i3 i4; rw [brStep_reg]; exact hoth i i1 i2 i3 i4
  · intro h1m
    have hx16 : ((bodyEnd s).getReg .x16).toNat = base + 4 * m - 4 := by
      rw [h16]; exact sub4_toNat base m hk (by omega)
    exact brStep_pc_taken _ _ hpe (by rw [hx16, hx31]; omega)
  · intro h0
    subst h0
    have hx16 : ((bodyEnd s).getReg .x16).toNat = base + 4 * 0 - 4 := by
      rw [h16]; exact sub4_toNat base 0 hk (by omega)
    exact brStep_pc_exit _ _ hpe (by rw [hx16, hx31]; omega)

theorem loop_run {im : Image} {pc0 : Word} (hc : CodeAt im pc0 loopCode)
    (d base : Nat) (hd0 : 0 < d) (hd : d ≤ 2 ^ 28) (hb : base % 4 = 0) (hb4 : 4 ≤ base) :
    ∀ m (s : MachineState) (r : Nat), s.pc = pc0 → r < d → base + 4 * m < 2 ^ 64 →
      s.getReg .x15 = BitVec.ofNat 64 d → s.getReg .x16 = addrOf base m →
      s.getReg .x17 = BitVec.ofNat 64 r → s.getReg .x31 = addrOf base 0 →
      (∀ j, j ≤ m → accessValid (addrOf base j) 4 = true) →
      ∃ c u, Steps im s (9 * (m + 1)) c u ∧
        u.pc = pc0 + 36#64 ∧
        u.getReg .x16 = addrOf base 0 - 4#64 ∧
        u.getReg .x17 = BitVec.ofNat 64 (runDiv d base s (m + 1) r).2 ∧
        u.getReg .x26 = s.getReg .x26 ||| orQ d base s (m + 1) r ∧
        (∀ a : Word, a.toNat % 4 = 0 →
          u.getWord32 a = ((runDiv d base s (m + 1) r).1).getWord32 a) ∧
        (∀ i, i ≠ .x16 → i ≠ .x17 → i ≠ .x18 → i ≠ .x26 → u.getReg i = s.getReg i) := by
  intro m
  induction m with
  | zero =>
    intro s r hpc hr hk x15 x16 x17 x31 hv
    obtain ⟨c, hs, h16, h17, h26, hmem, hoth, _, hpe⟩ :=
      loopIter hc hpc d base 0 r hd0 hd hr hb hb4 hk x15 x16 x17 x31 (hv 0 le_rfl)
    have e1 : runDiv d base s (0 + 1) r = divStep d base s 0 r := by
      rw [runDiv_succ, runDiv_zero]
    refine ⟨c, brStep (bodyEnd s), hs, hpe rfl, h16, ?_, ?_, ?_, hoth⟩
    · exact h17.trans (congrArg (fun p => BitVec.ofNat 64 p.2) e1.symm)
    · rw [h26, orQ_succ, orQ_zero]
      try simp
    · exact fun a _ => (hmem a).trans (congrArg (fun p => p.1.getWord32 a) e1.symm)
  | succ j ih =>
    intro s r hpc hr hk x15 x16 x17 x31 hv
    obtain ⟨c, hs, h16, h17, h26, hmem, hoth, hpt, _⟩ :=
      loopIter hc hpc d base (j + 1) r hd0 hd hr hb hb4 hk x15 x16 x17 x31 (hv _ le_rfl)
    have hr' : (divStep d base s (j + 1) r).2 < d := by
      rw [divStep_snd]; exact Nat.mod_lt _ hd0
    have hne : ∀ i : Reg, i ≠ .x16 → i ≠ .x17 → i ≠ .x18 → i ≠ .x26 →
        (brStep (bodyEnd s)).getReg i = s.getReg i := hoth
    obtain ⟨c2, u, hs2, hpcu, hu16, hu17, hu26, hum, huo⟩ :=
      ih (brStep (bodyEnd s)) (divStep d base s (j + 1) r).2 (hpt (by omega)) hr' (by omega)
        (by rw [hne .x15 (by decide) (by decide) (by decide) (by decide)]; exact x15)
        (h16.trans (addr_pred base j hk))
        h17
        (by rw [hne .x31 (by decide) (by decide) (by decide) (by decide)]; exact x31)
        (fun i hi => hv i (by omega))
    have hWt : WEq (brStep (bodyEnd s)) (divStep d base s (j + 1) r).1 := fun a _ => (brStep_word (bodyEnd s) a).trans (hmem a)
    obtain ⟨k1, k2, k3⟩ := runDiv_congr d base hb (j + 1) (brStep (bodyEnd s))
      (divStep d base s (j + 1) r).1 (divStep d base s (j + 1) r).2 (by omega) hWt
    have e1 : runDiv d base s (j + 1 + 1) r =
        runDiv d base (divStep d base s (j + 1) r).1 (j + 1) (divStep d base s (j + 1) r).2 :=
      runDiv_succ _ _ _ _ _
    refine ⟨c + c2, u, Steps.of_eq (Steps.trans hs hs2) (by omega) rfl, hpcu, hu16, ?_, ?_, ?_, ?_⟩
    · exact hu17.trans (congrArg (BitVec.ofNat 64) (k1.trans (congrArg Prod.snd e1).symm))
    · exact hu26.trans ((congrArg₂ (· ||| ·) h26 k2).trans
        ((BitVec.or_assoc _ _ _).trans (congrArg _ (orQ_succ d base s (j + 1) r).symm)))
    · exact fun a ha => (hum a ha).trans ((k3 a ha).trans
        (congrArg (fun p => p.1.getWord32 a) e1.symm))
    · exact fun i i1 i2 i3 i4 => (huo i i1 i2 i3 i4).trans (hoth i i1 i2 i3 i4)

#print axioms runDiv_congr
#print axioms loopIter
#print axioms loop_run
end Alias29.U2752.DivideLoop
