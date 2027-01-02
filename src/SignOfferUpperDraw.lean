import SignOfferUpperCode

/-! All three upper draws use the same reciprocal estimate algorithm.
Only a 128-bit subtraction is needed for the residual of the 144-bit input. -/
namespace Alias29.U2752.Signer.OfferUpper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open OfferZero (program region at_region Saved input pair)

open Uniform2752.CountScreen
open DrawResidual (words borrow)
variable {l : Level} {s t : MachineState}

structure Kept (s t : MachineState) : Prop where
  link : t.getReg .x1 = s.getReg .x1
  frame : t.getReg .x2 = s.getReg .x2
  caller : t.getReg .x31 = s.getReg .x31
  mem : ∀ a, t.getMem a = s.getMem a

theorem Kept.trans {u : MachineState} (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨b.link.trans a.link,b.frame.trans a.frame,b.caller.trans a.caller,
    fun p => (b.mem p).trans (a.mem p)⟩

def rank (l : Level) (s : MachineState) := (input s).toNat % newNX l.idx
def quotient (l : Level) (s : MachineState) := (input s).toNat / newNX l.idx

private def low (l : Level) := BitVec.ofNat 64 (newNX l.idx)
private def high (l : Level) := BitVec.ofNat 64 (newNX l.idx / 2^64)
private theorem modulus (l : Level) : words (high l) (low l) = newNX l.idx := by
  cases l <;> decide +kernel

private def guess (l : Level) (s : MachineState) :=
  rv64_mulhu ((s.getMem (s.getReg .x12 + 16) <<< (48:Nat)) |||
    (s.getMem (s.getReg .x12 + 8) >>> (16:Nat))) (Draw.reciprocal l.idx) >>> (31:Nat)

private theorem shift (l : Level) (src : s.getReg .x12 = 0x4040) :
    guess l s = Draw.estimate l.idx (input s) := by
  rw [Draw.estimate, input, ← DrawSteps.upper, guess, src, BitVec.or_comm, DrawSteps.mulHigh_eq]
  rfl

private structure Raw (l : Level) (s t : MachineState) : Prop where
  pc : t.pc = l.entry + 152
  keep : Kept s t
  q : t.getReg .x6 = guess l s
  lo : t.getReg .x8 = low l
  hi : t.getReg .x9 = high l
  residue : t.getReg .x11 = s.getMem (s.getReg .x12) - guess l s * low l
  rest : t.getReg .x12 = s.getMem (s.getReg .x12 + 8) - guess l s * high l -
    rv64_mulhu (guess l s) (low l) - borrow (s.getMem (s.getReg .x12)) (guess l s * low l)

private theorem raw (p : s.pc = l.entry) (src : s.getReg .x12 = 0x4040) :
    ∃ t, Steps program s 38 50 t ∧ Raw l s t := by
  cases l
  · have run := symRun_sound est1 (at_region 0x2690 38 (by decide) (by decide) (by decide))
      s p (by
        simp only [Result.obligs,est1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,src]
        decide)
    exact ⟨_,run,rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · have run := symRun_sound est2 (at_region 0x2c58 38 (by decide) (by decide) (by decide))
      s p (by
        simp only [Result.obligs,est2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,src]
        decide)
    exact ⟨_,run,rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · have run := symRun_sound est3 (at_region 0x31b4 38 (by decide) (by decide) (by decide))
      s p (by
        simp only [Result.obligs,est3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,src]
        decide)
    exact ⟨_,run,rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

private theorem subtract (a b c : Word) : a - b - c = a - (c + b) := by bv_omega

private theorem approx (p : s.pc = l.entry) (src : s.getReg .x12 = 0x4040) :
    let q := Draw.estimate l.idx (input s)
    ∃ t, Steps program s 38 50 t ∧ t.pc = l.entry + 152 ∧ Kept s t ∧
      t.getReg .x6 = q ∧ words (t.getReg .x9) (t.getReg .x8) = newNX l.idx ∧
      pair t = (input s).toNat - q.toNat * newNX l.idx := by
  intro q
  obtain ⟨t,e,h⟩ := raw p src
  refine ⟨_,e,h.pc,h.keep,h.q.trans (shift l src),by rw [h.hi,h.lo,modulus],?_⟩
  have prod := DrawResidual.product_words q (high l) (low l)
  rw [modulus] at prod
  obtain ⟨eq,sm,_⟩ := DrawResidual.residual l.lt (input s)
  rw [pair,h.residue,h.rest,shift l src,src,subtract _ (q * high l) (rv64_mulhu q (low l))]
  exact DrawResidual.sub_exact (lt_trans sm (by decide : (2:Nat)^113 < 2^128))
    eq (DrawResidual.low_words (s.getMem 0x4040) (s.getMem 0x4048) (s.getMem 0x4050)) prod

private theorem correct {r : Nat} (p : s.pc = l.entry + 164)
    (h : pair s = words (s.getReg .x9) (s.getReg .x8) + r) :
    ∃ t, Steps program s 5 5 t ∧ t.pc = l.entry + 184 ∧ Kept s t ∧
      t.getReg .x6 = s.getReg .x6 + 1 ∧ pair t = r := by
  have e := symRun_reloc OfferZero.adjust rfl (adjustment l) s p True.intro
  exact ⟨_,e,by cases l <;> rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl,OfferZero.subtractPair h⟩

theorem divide (p : s.pc = l.entry) (src : s.getReg .x12 = 0x4040) :
    ∃ t d c, Steps program s d c t ∧ d + 12 = c ∧ c ≤ 58 ∧ t.pc = l.entry + 184 ∧ Kept s t ∧
      (t.getReg .x6).toNat = quotient l s ∧ pair t = rank l s := by
  obtain ⟨t,e,pc,keep,q,num,z⟩ := approx p src
  obtain ⟨k,hk,f⟩ := (branches l).run pc
  rw [num,show l.entry+152+12 = l.entry+164 by cases l <;> rfl] at f
  have eq := (DrawResidual.residual l.lt (input s)).2.2
  rw [eq] at z
  obtain ⟨hn,_,bound,_⟩ := Draw.widths _ l.lt
  have rem := Nat.mod_lt (input s).toNat hn
  by_cases ok : (Draw.estimate l.idx (input s)).toNat = (input s).toNat / newNX l.idx
  · rw [if_pos ok,Nat.zero_add] at z
    rw [if_pos (z.trans_lt rem)] at f
    exact ⟨_,_,_,e.trans f,by omega,by omega,rfl,⟨keep.link,keep.frame,keep.caller,keep.mem⟩,
      (congrArg BitVec.toNat q).trans ok,z⟩
  rw [if_neg ok] at z
  rw [if_neg (by omega)] at f
  obtain ⟨u,g,pu,h,r,v⟩ := correct (l:=l) (s:=t.setPC (l.entry + 164)) (r:=rank l s) rfl
    (show pair t = words (t.getReg .x9) (t.getReg .x8) + rank l s by rw [num]; exact z)
  refine ⟨_,_,_,(e.trans f).trans g,by omega,by omega,pu,
    keep.trans (t:=t) ⟨h.link,h.frame,h.caller,h.mem⟩,?_,v⟩
  change u.getReg .x6 = t.getReg .x6 + 1 at r
  have fit : quotient l s < 2^33 :=
    (Nat.div_lt_iff_lt_mul hn).mpr ((input s).isLt.trans_le bound)
  have ⟨lo,hi⟩ := Draw.estimate_bounds l.lt (input s)
  rw [r,q,BitVec.toNat_add,show (1:Word).toNat = 1 from rfl]
  unfold quotient at *
  omega

end Alias29.U2752.Signer.OfferUpper
