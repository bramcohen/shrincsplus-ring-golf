import SignLogOwnerShort2752
import SignOfferZero

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.Signer.OfferZero.Capped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open DrawResidual (words)
variable {s t u : MachineState} {pc : Word} {n : Nat}

open Uniform2752.CountScreen (newNX)
open DrawResidual (borrow)

private def low : Word := BitVec.ofNat 64 (newNX 0)
private def high : Word := BitVec.ofNat 64 (newNX 0 / 2^64)
private theorem modulus : words high low = newNX 0 := by decide +kernel

open Uniform2752.CountScreen
private def top (s : MachineState) : Word :=
  ((s.getMem 0x4050 <<< (48 : Nat)) ||| (s.getMem 0x4048 >>> (16 : Nat)))

private theorem shift (s : MachineState) :
    rv64_mulhu (top s) (Draw.reciprocal 0) >>> (31 : Nat) = Draw.estimate 0 (input s) := by
  rw [Draw.estimate, input, ← DrawSteps.upper, top, BitVec.or_comm, DrawSteps.mulHigh_eq]

private theorem subtract (a b c : Word) : a - b - c = a - (c + b) := by bv_omega

private theorem approx (p : s.pc = 0x2134) (src : s.getReg .x12 = 0x4040) :
    let q := Draw.estimate 0 (input s)
    ∃ t, Steps SignerLog.image s 38 50 t ∧ t.pc = 0x21cc ∧ Saved s t ∧
      t.getReg .x6 = q ∧ words (t.getReg .x9) (t.getReg .x8) = newNX 0 ∧
      pair t = (input s).toNat - q.toNat * newNX 0 := by
  intro q
  have e := symRun_reloc estimate rfl ((show CodeAt SignerLog.image 0x2134 (region 0x2134 38) from
    CodeAt.of_take (by decide) (by decide) (by decide) rfl)) s p (by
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

private theorem correct {r : Nat} (p : s.pc = 0x21d8)
    (h : pair s = words (s.getReg .x9) (s.getReg .x8) + r) :
    ∃ t, Steps SignerLog.image s 5 5 t ∧ t.pc = 0x21ec ∧ Saved s t ∧
      t.getReg .x6 = s.getReg .x6 + 1 ∧ pair t = r := by
  have e := symRun_reloc adjust rfl ((show CodeAt SignerLog.image 0x21d8 (region 0x21d8 5) from
    CodeAt.of_take (by decide) (by decide) (by decide) rfl)) s p True.intro
  exact ⟨_, e, rfl, ⟨rfl,rfl,fun _ => rfl⟩, rfl, subtractPair h⟩

theorem divide (p : s.pc = 0x2134) (src : s.getReg .x12 = 0x4040) :
    ∃ t d c, Steps SignerLog.image s d c t ∧ c ≤ 58 ∧ t.pc = 0x21ec ∧ Saved s t ∧
      (t.getReg .x6).toNat = quotient s ∧ pair t = rank s := by
  obtain ⟨t,e,pc,keep,q,num,z⟩ := approx p src
  obtain ⟨k,hk,f⟩ := drawBranches.run pc
  have bs : SignerLog.Scan.Walk.Placed Signer.image [(0x21cc,region 0x21cc 10)] :=
    ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  have dst : SignerLog.Scan.Walk.Placed SignerLog.image [(0x21cc,region 0x21cc 10)] :=
    ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  have f := SignerLog.Scan.Walk.ownerSteps bs dst (k := 3)
    (by rw [pc]; decide +kernel) f hk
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

#print axioms divide
end Alias29.U2752.Signer.OfferZero.Capped
