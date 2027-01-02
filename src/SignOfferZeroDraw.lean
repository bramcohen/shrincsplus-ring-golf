import SignOfferZeroCode

/-! HT0 uses the same three unsigned branches for the residual
correction and the split-table product test. -/
namespace Alias29.U2752.Signer.OfferZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open DrawResidual (words)
variable {s t u : MachineState} {pc : Word} {n : Nat}

def pair (s : MachineState) := words (s.getReg .x12) (s.getReg .x11)

structure Compare (pc dest : Word) (lo hi : Reg) (a b : BitVec 13) : Prop where
  first : ∀ s : MachineState, s.pc = pc →
    fetch program s = some (.base (.BLTU .x12 hi a))
  second : ∀ s : MachineState, s.pc = pc+4 →
    fetch program s = some (.base (.BNE .x12 hi 8))
  third : ∀ s : MachineState, s.pc = pc+8 →
    fetch program s = some (.base (.BLTU .x11 lo b))
  high : pc + signExtend13 a = dest
  low : pc + 8 + signExtend13 b = dest

theorem drawBranches : Compare 0x21cc 0x21ec .x8 .x9 32 24 := by
  have h := at_region 0x21cc 3 (by decide) (by decide) (by decide)
  exact ⟨fun s p => (h.fetch s p).trans rfl, fun s p => (h.tail.fetch s p).trans rfl,
    fun s p => (h.tail.tail.fetch s p).trans rfl, rfl, rfl⟩

theorem rowBranches : Compare 0x2240 0x2268 .x7 .x28 40 32 := by
  have h := at_region 0x2240 3 (by decide) (by decide) (by decide)
  exact ⟨fun s p => (h.fetch s p).trans rfl, fun s p => (h.tail.fetch s p).trans rfl,
    fun s p => (h.tail.tail.fetch s p).trans rfl, rfl, rfl⟩

private theorem ltStep {i j : Reg} {a : BitVec 13}
    (f : fetch program s = some (.base (.BLTU i j a))) :
    Steps program s 1 1 (s.setPC (if (s.getReg i).toNat < (s.getReg j).toNat
      then s.pc + signExtend13 a else s.pc + 4)) := by
  refine .step f ?_ (.refl _)
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,if_true,execInstrBr,BitVec.ult,
    decide_eq_true_eq]
  split <;> rfl

private theorem neStep {i j : Reg} (f : fetch program s = some (.base (.BNE i j 8))) :
    Steps program s 1 1 (s.setPC (if s.getReg i ≠ s.getReg j
      then s.pc + 8 else s.pc + 4)) := by
  refine .step f ?_ (.refl _)
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,if_true,execInstrBr,bne_iff_ne]
  split <;> rfl

theorem Compare.run {dest : Word} {lo hi : Reg} {a b : BitVec 13}
    (h : Compare pc dest lo hi a b) (p : s.pc = pc) :
    ∃ k, k ≤ 3 ∧ Steps program s k k
      (s.setPC (if pair s < words (s.getReg hi) (s.getReg lo) then dest else pc+12)) := by
  have l := (s.getReg .x11).isLt
  have r := (s.getReg lo).isLt
  have f := ltStep (h.first s p)
  rw [p,h.high] at f
  by_cases less : (s.getReg .x12).toNat < (s.getReg hi).toNat
  · rw [if_pos less] at f
    rw [if_pos (by unfold pair words; omega)]
    exact ⟨1,by decide,f⟩
  rw [if_neg less] at f
  have m := neStep (h.second (s.setPC (pc+4)) rfl)
  change Steps program _ 1 1 (s.setPC (if s.getReg .x12 ≠ s.getReg hi then
    pc+4+8 else pc+4+4)) at m
  rw [show pc+4+8 = pc+12 by rw [BitVec.add_assoc]; rfl,
    show pc+4+4 = pc+8 by rw [BitVec.add_assoc]; rfl] at m
  by_cases ne : s.getReg .x12 ≠ s.getReg hi
  · have hn : (s.getReg .x12).toNat ≠ (s.getReg hi).toNat :=
      fun e => ne (BitVec.eq_of_toNat_eq e)
    rw [if_pos ne] at m
    rw [if_neg (by unfold pair words; omega)]
    exact ⟨2,by decide,f.trans m⟩
  rw [if_neg ne] at m
  have e := not_ne_iff.mp ne
  have g := ltStep (h.third (s.setPC (pc+8)) rfl)
  change Steps program _ 1 1 (s.setPC (if (s.getReg .x11).toNat < (s.getReg lo).toNat
    then pc+8+signExtend13 b else pc+8+4)) at g
  rw [h.low, show pc+8+4 = pc+12 by rw [BitVec.add_assoc]; rfl] at g
  have eq : pair s < words (s.getReg hi) (s.getReg lo) ↔
      (s.getReg .x11).toNat < (s.getReg lo).toNat := by
    rw [pair,e,words,words]
    omega
  simp only [eq]
  exact ⟨3,le_rfl,(f.trans m).trans g⟩

/-! Recover the quotient and rank from the first 144 bits of the
HT0 answer, including the one possible residual correction. -/

open Uniform2752.CountScreen (newNX)
open DrawResidual (borrow)

def input (s : MachineState) :=
  Uniform2752.CountScreen.Draw.assemble (s.getMem 0x4040) (s.getMem 0x4048) (s.getMem 0x4050)
def quotient (s : MachineState) := (input s).toNat / newNX 0
def rank (s : MachineState) := (input s).toNat % newNX 0

private def low : Word := BitVec.ofNat 64 (newNX 0)
private def high : Word := BitVec.ofNat 64 (newNX 0 / 2^64)
private theorem modulus : words high low = newNX 0 := by decide +kernel

structure Saved (s t : MachineState) : Prop where
  link : t.getReg .x1 = s.getReg .x1
  frame : t.getReg .x2 = s.getReg .x2
  mem : ∀ a, t.getMem a = s.getMem a

theorem Saved.trans (a : Saved s t) (b : Saved t u) : Saved s u :=
  ⟨b.link.trans a.link, b.frame.trans a.frame, fun p => (b.mem p).trans (a.mem p)⟩

open Uniform2752.CountScreen
private def top (s : MachineState) : Word :=
  ((s.getMem 0x4050 <<< (48 : Nat)) ||| (s.getMem 0x4048 >>> (16 : Nat)))

private theorem shift (s : MachineState) :
    rv64_mulhu (top s) (Draw.reciprocal 0) >>> (31 : Nat) = Draw.estimate 0 (input s) := by
  rw [Draw.estimate, input, ← DrawSteps.upper, top, BitVec.or_comm, DrawSteps.mulHigh_eq]

private theorem subtract (a b c : Word) : a - b - c = a - (c + b) := by bv_omega

private theorem approx (p : s.pc = 0x2134) (src : s.getReg .x12 = 0x4040) :
    let q := Draw.estimate 0 (input s)
    ∃ t, Steps program s 38 50 t ∧ t.pc = 0x21cc ∧ Saved s t ∧
      t.getReg .x6 = q ∧ words (t.getReg .x9) (t.getReg .x8) = newNX 0 ∧
      pair t = (input s).toNat - q.toNat * newNX 0 := by
  intro q
  have e := symRun_reloc estimate rfl (at_region 0x2134 38 (by decide) (by decide)
    (by decide)) s p (by
      simp only [Result.obligs, estimate.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, src]
      decide)
  refine ⟨_, e, rfl, ⟨rfl, rfl, fun _ => rfl⟩, ?_, modulus, ?_⟩
  · simp only [SymState.toState_getReg, estimate.res, RegFile.get, E.eval, BinOp.eval, src]
    exact shift s
  · have prod := DrawResidual.product_words q high low
    rw [modulus] at prod
    obtain ⟨eq,sm,_⟩ := DrawResidual.residual (l:=0) (by decide) (input s)
    have h := DrawResidual.sub_exact (lt_trans sm (by decide : (2:Nat)^113 < 2^128))
      eq (DrawResidual.low_words (s.getMem 0x4040) (s.getMem 0x4048) (s.getMem 0x4050)) prod
    rw [← subtract] at h
    simp only [pair, SymState.toState_getReg, estimate.res, RegFile.get, E.eval, BinOp.eval, src]
    let raw := rv64_mulhu (top s) (Draw.reciprocal 0) >>> (31:Nat)
    change words (s.getMem 0x4048 - raw*high - rv64_mulhu raw low -
      borrow (s.getMem 0x4040) (raw*low)) (s.getMem 0x4040 - raw*low) = _
    rw [show raw = q from shift s]
    exact h

theorem pair_lt (s : MachineState) : pair s < 2^128 := by
  unfold pair words
  have := (s.getReg .x12).isLt
  have := (s.getReg .x11).isLt
  omega

theorem subtractPair {r : Nat} {a b : Word} (h : pair s = words a b + r) :
    words (s.getReg .x12 - a - borrow (s.getReg .x11) b) (s.getReg .x11 - b) = r := by
  have sm := pair_lt s
  exact DrawResidual.sub_exact (by omega : r < 2^128) h
    (Nat.mod_eq_of_lt sm).symm (Nat.mod_eq_of_lt (by omega)).symm

private theorem correct {r : Nat} (p : s.pc = 0x21d8)
    (h : pair s = words (s.getReg .x9) (s.getReg .x8) + r) :
    ∃ t, Steps program s 5 5 t ∧ t.pc = 0x21ec ∧ Saved s t ∧
      t.getReg .x6 = s.getReg .x6 + 1 ∧ pair t = r := by
  have e := symRun_reloc adjust rfl (at_region 0x21d8 5 (by decide) (by decide)
    (by decide)) s p True.intro
  exact ⟨_, e, rfl, ⟨rfl,rfl,fun _ => rfl⟩, rfl, subtractPair h⟩

theorem divide (p : s.pc = 0x2134) (src : s.getReg .x12 = 0x4040) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 58 ∧ t.pc = 0x21ec ∧ Saved s t ∧
      (t.getReg .x6).toNat = quotient s ∧ pair t = rank s := by
  obtain ⟨t,e,pc,keep,q,num,z⟩ := approx p src
  obtain ⟨k,hk,f⟩ := drawBranches.run pc
  rw [num] at f
  have eq := (DrawResidual.residual (l:=0) (by decide) (input s)).2.2
  rw [eq] at z
  obtain ⟨hn,_,bound,_⟩ := Draw.widths 0 (by decide)
  have rem := Nat.mod_lt (input s).toNat hn
  by_cases ok : (Draw.estimate 0 (input s)).toNat = (input s).toNat / newNX 0
  · rw [if_pos ok,Nat.zero_add] at z
    rw [if_pos (z.trans_lt rem)] at f
    exact ⟨_,_,_,e.trans f,by omega,rfl,⟨keep.link,keep.frame,keep.mem⟩,
      (congrArg BitVec.toNat q).trans ok,z⟩
  rw [if_neg ok] at z
  rw [if_neg (by omega)] at f
  obtain ⟨u,g,pu,h,r,v⟩ := correct (s:=t.setPC 0x21d8) (r:=rank s) rfl
    (show pair t = words (t.getReg .x9) (t.getReg .x8) + rank s by rw [num]; exact z)
  refine ⟨_,_,_,(e.trans f).trans g,by omega,pu,
    keep.trans (t:=t) ⟨h.link,h.frame,h.mem⟩,?_,v⟩
  change u.getReg .x6 = t.getReg .x6 + 1 at r
  have scale : quotient s < 2^33 :=
    (Nat.div_lt_iff_lt_mul hn).mpr ((input s).isLt.trans_le bound)
  have ⟨lo,hi⟩ := Draw.estimate_bounds (l:=0) (by decide) (input s)
  rw [r,q,BitVec.toNat_add,show (1:Word).toNat = 1 from rfl]
  unfold quotient at *
  omega

end Alias29.U2752.Signer.OfferZero
