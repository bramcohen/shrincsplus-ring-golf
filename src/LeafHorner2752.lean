import LeafPolyCall2752

/-! Reverse traversal of the coefficient words in both HT3 images. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

/-- Coefficient zero is visited last. -/
def horner (cs : Nat → Triple) (x d : Word) : Nat → Triple → Triple
  | 0, a => a
  | n+1, a => horner cs x d n (madd a x (cs n) d).2

def polyRegs : List Reg := [.x16,.x17,.x18,.x30] ++ callRegs
def polyPC (sign : Bool) := chain sign + 36

variable {sign : Bool} {site : Site} {s t : MachineState} {i : Nat}

private def readCode := ((chainCode false).drop 9).take 4
abbrev readPart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x30) (.c 0xffffffffffffffe8#64))
  ⟨⟨{ RegFile.init with r16 := (.ld e0), r17 := (.ld (.bin .add (.reg .x30) (.c 0xfffffffffffffff0#64))), r18 := (.ld (.bin .add (.reg .x30) (.c 0xfffffffffffffff8#64))), r30 := e0 }, [], [.valid ⟨(some (.reg .x30)), 0xfffffffffffffff8#64⟩ 8, .valid ⟨(some (.reg .x30)), 0xfffffffffffffff0#64⟩ 8, .valid ⟨(some (.reg .x30)), 0xffffffffffffffe8#64⟩ 8]⟩, (.c 0x1010#64), .fuel, 4, 4⟩
theorem readPart : (symRun {} readCode 0x1000 4) = some readPart.res := by rfl

namespace Site

def polyPC (site : Site) := chain site + 36

private theorem read (pc : s.pc = polyPC site) (small : i < 25)
    (ptr : s.getReg .x30 = coeff (i+1)) :
    ∃ t, Steps (image site) s 4 4 t ∧ t.pc = callPC site true ∧
      RegsPreserved polyRegs s t ∧ t.mem = s.mem ∧
      t.getReg .x30 = coeff i ∧ acc t = acc s ∧ addend t = words s i := by
  have code : CodeAt (image site) (polyPC site) readCode :=
    CodeAt.sub (chain_at site) 9 4 (by simp [prefixCode,chainCode])
  rw [coeff_succ] at ptr
  have sub (k d : Word) (h : 24 + k = d) : s.getReg .x30 + k = coeff i + d := by
    rw [ptr, BitVec.add_assoc, h]
  have low : s.getReg .x30 + (-24#64) = coeff i := by
    rw [sub _ 0 (by decide), add_zero]
  have mid := sub (-16#64) 8 (by decide)
  have high := sub (-8#64) 16 (by decide)
  have valid : accessValid (coeff i) 8 = true := by
    simpa using valid_coeff small (d := 0) (by decide)
  have run := symRun_reloc readPart rfl code s pc (by
    simp only [Result.obligs, readPart.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨?_, ?_, ?_⟩
    · erw [high]; exact valid_coeff small (by decide)
    · erw [mid]; exact valid_coeff small (by decide)
    · erw [low]; exact valid)
  refine ⟨_, run, bv_reloc_off _ 36 0x1010 52 (by decide),
    SymState.regsPreserved rfl _ _, rfl, low, rfl, ?_⟩
  change (s.getMem (s.getReg .x30 + (-24#64)), s.getMem (s.getReg .x30 + (-16#64)),
    s.getMem (s.getReg .x30 + (-8#64))) = _
  rw [low, mid, high]
  rfl

private theorem branch (pc : s.pc = callPC site true + 4) (small : i < 25)
    (ptr : s.getReg .x30 = coeff i) (beg : s.getReg .x29 = 0x5000) :
    Steps (image site) s 1 1 (s.setPC (if i = 0 then chain site + 60 else polyPC site)) := by
  have atPc : s.pc = chain site + 56 := pc.trans (by rw [callPC, if_pos rfl, BitVec.add_assoc]; rfl)
  have f : fetch (image site) s = some (.base (.BNE .x30 .x29 (-20))) :=
    (CodeAt.fetch_at (chain_at site) 14 0xffdf16e3 rfl s atPc).trans rfl
  refine .step f ?_ (.refl _)
  rw [classify_sound (m := .branch .ne .x30 .x29 (-20)) rfl, Micro.exec, ptr, beg,
    atPc, CmpOp.eval]
  by_cases h : i = 0
  · subst i
    rw [if_neg (by decide), if_pos rfl, BitVec.add_assoc]
    rfl
  · have ne : coeff i ≠ 0x5000 := by
      intro same
      have e := congrArg BitVec.toNat same
      rw [coeff_nat (by omega)] at e
      change 0x5000 + 24*i = 0x5000 at e
      omega
    rw [if_pos (bne_iff_ne.mpr ne), if_neg h, BitVec.add_assoc]
    rfl

/-- The loop runs on arbitrary memory and returns the exact word
recurrence, including the effect of every corrected multiply-add. -/
theorem poly_run (n : Nat) (small : n ≤ 25)
    (pc : s.pc = if n = 0 then chain site + 60 else polyPC site)
    (ptr : s.getReg .x30 = coeff n) (beg : s.getReg .x29 = 0x5000) :
    ∃ t, Steps (image site) s (46*n) (67*n) t ∧ t.pc = chain site + 60 ∧
      RegsPreserved polyRegs s t ∧ t.mem = s.mem ∧
      acc t = horner (words s) (s.getReg .x19) (s.getReg .x26) n (acc s) := by
  induction n generalizing s with
  | zero => exact ⟨s, .refl _, pc, .refl _ _, rfl, rfl⟩
  | succ i ih =>
    obtain ⟨u, ru, upc, ur, um, ui, ua, ub⟩ := read pc small ptr
    obtain ⟨v, rv, vpc, vr, vm, out⟩ := call_run upc
    have same : RegsPreserved polyRegs s v := ur.trans vr (fun _ h => h) (by decide)
    have vi := (vr .x30 (by decide)).trans ui
    have vb := (same .x29 (by decide)).trans beg
    have b := branch vpc small vi vb
    set w := v.setPC _ with hw
    obtain ⟨t, rt, tpc, tr, tm, ta⟩ := ih (s := w) (by omega) rfl vi vb
    have wr : RegsPreserved polyRegs s w := fun x h => MachineState.getReg_setPC.trans (same x h)
    have wm : w.mem = s.mem := vm.trans um
    refine ⟨t, (((ru.trans rv).trans b).trans rt).of_eq (by omega) (by omega), tpc,
      fun x h => (tr x h).trans (wr x h), tm.trans wm, ?_⟩
    have words_eq : words w = words s := by
      unfold words MachineState.getMem
      rw [wm]
    have val : acc w = (madd (acc s) (s.getReg .x19) (words s i) (s.getReg .x26)).2 := by
      rw [ua, ub, ur .x19 (by decide), ur .x26 (by decide)] at out
      exact congrArg Prod.snd out
    rw [ta, words_eq, wr .x19 (by decide), wr .x26 (by decide), val, horner]

end Site

theorem poly_run (n : Nat) (small : n ≤ 25)
    (pc : s.pc = if n = 0 then chain sign + 60 else polyPC sign)
    (ptr : s.getReg .x30 = coeff n) (beg : s.getReg .x29 = 0x5000) :
    ∃ t, Steps (image sign) s (46*n) (67*n) t ∧ t.pc = chain sign + 60 ∧
      RegsPreserved polyRegs s t ∧ t.mem = s.mem ∧
      acc t = horner (words s) (s.getReg .x19) (s.getReg .x26) n (acc s) :=
  Site.poly_run (site := .top sign) n small pc ptr beg

#print axioms poly_run
end Alias29.U2752.LeafPoly
