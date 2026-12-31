import SignOfferZeroCode
import SignHalf2752
-- measurement only, never merge: StrataKtcT2 cee444f0a
set_option debug.skipKernelTC true
section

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

#print axioms Compare.run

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

#print axioms divide

end Alias29.U2752.Signer.OfferZero
end
section

/-! The shared HT0 decoder supplies the half contract. The two callers use
disjoint output buffers. Each must retain the other half and the table. -/
namespace Alias29.U2752.Signer.OfferZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open Uniform2752.Rank (ways half)

export HalfDecode (ptr count Table Half)

/-! One iteration of the split-table search. Products and comparisons use
both limbs. The zero-count case goes to the next row without changing the rank. -/

open DrawResidual (words)
variable {s t u : MachineState} {pc : Word} {n : Nat}
variable {j v : Nat}

structure Kept (s t : MachineState) : Prop where
  frame : t.getReg .x2 = s.getReg .x2
  link : t.getReg .x31 = s.getReg .x31
  mem : ∀ a, t.getMem a = s.getMem a

theorem Kept.trans (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨b.frame.trans a.frame,b.link.trans a.link,fun p => (b.mem p).trans (a.mem p)⟩

theorem Kept.table (a : Kept s t) (tab : Table s) : Table t := by
  intro k hk i hi
  rw [a.mem]
  exact tab k hk i hi

theorem ptr_nat {k : Nat} (hk : k ≤ 11) (hj : j ≤ 435) :
    (ptr k j).toNat = 0x28200 + k*8192 + j*8 := by
  rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem ptr_valid {k : Nat} (hk : k ≤ 11) (hj : j ≤ 435) :
    accessValid (ptr k j) 8 = true := by
  apply accessValid_of_nat
  · rw [ptr_nat hk hj]; unfold MEMORY_BYTES; omega
  · rw [ptr_nat hk hj]; omega

private theorem prod (x y : Word) : words (rv64_mulhu x y) (x*y) = x.toNat * y.toNat := by
  have t := DrawResidual.product_words x 0 y
  have e : words 0 y = y.toNat := Nat.zero_add _
  have sm : x.toNat * y.toNat < 2^128 := BitVec.toNat_mul_toNat_lt
  rw [e,Nat.mod_eq_of_lt sm,
    show x * (0:Word) = 0#64 from BitVec.mul_zero, BitVec.add_zero] at t
  exact t

def block (j : Nat) := count 11 j * count 10 (435-j)

structure Row (s : MachineState) (j v : Nat) : Prop where
  tab : Table s
  left : s.getReg .x8 = ptr 11 j
  right : s.getReg .x9 = ptr 10 (435-j)
  index : pair s = v

theorem start (p : s.pc = 0x221c) (tab : Table s) :
    ∃ t, Steps program s 5 5 t ∧ t.pc = 0x2230 ∧ Row t 0 (pair s) ∧
      t.getReg .x31 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have e := symRun_reloc hit rfl (at_region 0x221c 5 (by decide) (by decide)
    (by decide)) s p True.intro
  exact ⟨_,e,rfl,⟨fun k hk i hi => tab k hk i hi,rfl,rfl,rfl⟩,rfl,rfl,fun _ => rfl⟩

private theorem load (p : s.pc = 0x2230) (row : Row s j v) (hj : j ≤ 435) :
    ∃ t, Steps program s 4 10 t ∧ t.pc = 0x2240 ∧ Kept s t ∧ Row t j v ∧
      words (t.getReg .x28) (t.getReg .x7) = block j ∧
      (t.getReg .x15).toNat = count 10 (435-j) := by
  have l : accessValid (s.getReg .x8) 8 = true := by
    rw [row.left]; exact ptr_valid (by decide) hj
  have r : accessValid (s.getReg .x9) 8 = true := by
    rw [row.right]; exact ptr_valid (by decide) (by omega)
  have e := symRun_reloc bucket rfl (at_region 0x2230 4 (by decide) (by decide)
    (by decide)) s p (by
      simpa [Result.obligs,bucket.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using And.intro r l)
  refine ⟨_,e,rfl,⟨rfl,rfl,fun _ => rfl⟩,
    ⟨fun k hk i hi => row.tab k hk i hi,row.left,row.right,row.index⟩,?_,?_⟩
  · change words (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))
      (s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9)) = _
    rw [prod,row.left,row.right,row.tab _ (by decide) _ hj,row.tab _ (by decide) _ (by omega)]
    rfl
  · change (s.getMem (s.getReg .x9)).toNat = _
    rw [row.right]
    exact row.tab _ (by decide) _ (by omega)

theorem test (p : s.pc = 0x2230) (row : Row s j v) (hj : j ≤ 435) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 13 ∧
      t.pc = (if v < block j then 0x2268 else 0x224c) ∧ Kept s t ∧ Row t j v ∧
      words (t.getReg .x28) (t.getReg .x7) = block j ∧
      (t.getReg .x15).toNat = count 10 (435-j) := by
  obtain ⟨t,e,pc,k,h,x,y⟩ := load p row hj
  obtain ⟨n,hn,f⟩ := rowBranches.run pc
  rw [x,h.index] at f
  exact ⟨_,_,_,e.trans f,by omega,rfl,⟨k.frame,k.link,k.mem⟩,
    ⟨fun a b c d => h.tab a b c d,h.left,h.right,h.index⟩,x,y⟩

private theorem ptr_succ (k i : Nat) : ptr k i + 8 = ptr k (i+1) := by
  unfold ptr
  rw [show 0x28200+k*8192+(i+1)*8 = 0x28200+k*8192+i*8+8 by omega]
  exact (BitVec.ofNat_add ..).symm

theorem skip (p : s.pc = 0x224c) (row : Row s j v) (hj : j < 435)
    (x : words (s.getReg .x28) (s.getReg .x7) = block j) (ge : block j ≤ v) :
    ∃ t, Steps program s 7 7 t ∧ t.pc = 0x2230 ∧ Kept s t ∧ Row t (j+1) (v - block j) := by
  have e := symRun_reloc advance rfl (at_region 0x224c 7 (by decide) (by decide)
    (by decide)) s p True.intro
  have next : ptr 10 (435-j) = ptr 10 (435-(j+1)) + 8 := by
    rw [ptr_succ,show 435-(j+1)+1 = 435-j by omega]
  refine ⟨_,e,rfl,⟨rfl,rfl,fun _ => rfl⟩,⟨fun a b c d => row.tab a b c d,?_,?_,?_⟩⟩
  · change s.getReg .x8 + 8 = _
    rw [row.left,ptr_succ]
  · change s.getReg .x9 + 18446744073709551608#64 = _
    rw [row.right,next,BitVec.add_assoc,show (8:Word) + 18446744073709551608#64 = 0#64 from rfl,
        BitVec.add_zero]
  · exact subtractPair (s:=s) (a:=s.getReg .x28) (b:=s.getReg .x7)
      (by rw [row.index,x,Nat.add_sub_of_le ge])

#print axioms test
#print axioms skip

/-! The split search terminates at the sum and residual rank returned by
the reference decoder, with an instruction bound linear in that sum. -/

open Finset
open Uniform2752.CountScreen (newNX layer counts)
open Uniform2752

variable {r : Nat}

def selected (r : Nat) := Rank.seek block 436 r

theorem widths_zero : (layer 0).widths = (fun _ : Fin 21 => 54) := by
  funext i
  exact Uniform2752.CountScreen.geometry.2.2 0 (by decide) i

theorem selected_spec (small : r < newNX 0) :
    (selected r).1 ≤ 435 ∧ (selected r).2 < block (selected r).1 ∧
      (∑ i ∈ range (selected r).1, block i) + (selected r).2 = r := by
  have h : (Rank.words (layer 0).widths 435).card = newNX 0 := (counts (l:=0) (by decide)).1
  rw [widths_zero] at h
  have e : (∑ i ∈ range 436, block i) = newNX 0 :=
    (Rank.by_sum (m:=11) (n:=10) (fun _ => 54) 435).symm.trans h
  have spec := Rank.seek_spec block 436 r (by rw [e]; exact small)
  exact ⟨Nat.le_of_lt_succ spec.1,spec.2⟩

private theorem walk (k : Nat) (p : s.pc = 0x2230) (row : Row s j v)
    (bound : j+k ≤ 435) (lt : r < block (j+k))
    (eq : (∑ i ∈ range k, block (j+i)) + r = v) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 20*k + 13 ∧
      t.pc = 0x2268 ∧ Kept s t ∧ Row t (j+k) r ∧
      (t.getReg .x15).toNat = count 10 (435-(j+k)) := by
  induction k generalizing s j v with
  | zero =>
    simp only [range_zero,sum_empty,zero_add] at eq
    subst v
    obtain ⟨t,d,c,e,le,pt,keep,h,_,div⟩ := test p row bound
    rw [if_pos (show r < block j from lt)] at pt
    exact ⟨_,_,_,e,le,pt,keep,h,div⟩
  | succ k ih =>
    rw [sum_range_succ'] at eq
    have shift : (fun i => block (j+(i+1))) = (fun i => block (j+1+i)) := by
      funext i
      rw [show j+(i+1) = j+1+i by omega]
    rw [shift] at eq
    change (∑ i ∈ range k, block (j+1+i)) + block j + r = v at eq
    have ge : block j ≤ v := by omega
    obtain ⟨t,d,c,e,le,pt,keep,h,x,_⟩ := test p row (by omega)
    rw [if_neg (Nat.not_lt.mpr ge)] at pt
    obtain ⟨u,f,pu,h',row'⟩ := skip pt h (by omega) x ge
    rw [show j+k.succ = j+1+k by omega] at lt ⊢
    obtain ⟨w,m,n,g,cost,pw,k',row'',div⟩ :=
      ih pu row' (by omega) lt (by omega)
    exact ⟨_,_,_,(e.trans f).trans g,by omega,pw,(keep.trans h').trans k',row'',div⟩

theorem search (p : s.pc = 0x2230) (row : Row s 0 v) (small : v < newNX 0) :
    let j := (selected v).1
    let r := (selected v).2
    ∃ t d c, Steps program s d c t ∧ c ≤ 20*j + 13 ∧
      t.pc = 0x2268 ∧ Kept s t ∧ Row t j r ∧
      (t.getReg .x15).toNat = count 10 (435-j) := by
  obtain ⟨le,lt,eq⟩ := selected_spec small
  simpa only [Nat.zero_add] using
    (walk (selected v).1 (r:=(selected v).2) p row (by omega)
      (by simpa only [Nat.zero_add] using lt)
      (by simpa only [Nat.zero_add] using eq))

theorem right_bound (i : Nat) : count 10 i < 2^63 := by
  rw [count, Rank.ways_eq,Rank.words]
  refine lt_of_le_of_lt (Finset.card_filter_le ..) ?_
  simp only [Uniform2753.CountScreen.box, Fintype.card_piFinset, card_range, prod_const,
    card_univ,Fintype.card_fin]
  decide

#print axioms search
#print axioms right_bound

end Alias29.U2752.Signer.OfferZero
end
section

/-! The split row provides a nonzero divisor that fits the preconditions
of the 128-by-64 subroutine. Both resulting ranks fit a machine word. -/
namespace Alias29.U2752.Signer.OfferZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u : MachineState} {pc : Word} {n : Nat}
variable {j v : Nat}

private theorem callDiv (p : s.pc = 0x2268) :
    ∃ t, Steps program s 4 4 t ∧ t.pc = 0x151c ∧ t.getReg .x1 = 0x2278 ∧
      Kept s t ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧
      t.getReg .x12 = s.getReg .x15 := by
  have e := symRun_reloc prepareDiv rfl (at_region 0x2268 3 (by decide) (by decide)
    (by decide)) s p True.intro
  have h := at_region 0x2274 1 (by decide) (by decide) (by decide)
  have f := Steps.of_jal_ra (off := 0x1ff2a8#21)
    ((h.fetch (prepareDiv.res.st.toState s 0x2274) rfl).trans rfl)
  have jump : (0x2274:Word) + signExtend21 0x1ff2a8#21 = 0x151c := by decide +kernel
  exact ⟨_,e.trans f,jump,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

structure Ranks (s : MachineState) (j v : Nat) : Prop where
  left : s.getReg .x8 = ptr 11 j
  right : s.getReg .x9 = ptr 10 (435-j)
  quo : s.getReg .x10 = BitVec.ofNat 64 (v / count 10 (435-j))
  rem : s.getReg .x12 = BitVec.ofNat 64 (v % count 10 (435-j))

theorem bounds (h : v < block j) :
    0 < count 10 (435-j) ∧ v / count 10 (435-j) < count 11 j ∧
    v % count 10 (435-j) < count 10 (435-j) := by
  unfold block at h
  have pos : 0 < count 10 (435-j) := Nat.pos_of_ne_zero (by
    intro z; rw [z, Nat.mul_zero] at h; omega)
  exact ⟨pos,(Nat.div_lt_iff_lt_mul pos).mpr h,Nat.mod_lt _ pos⟩

theorem splitDiv (p : s.pc = 0x2268) (row : Row s j v)
    (div : (s.getReg .x15).toNat = count 10 (435-j))
    (hj : j ≤ 435) (h : v < block j) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 658 ∧ t.pc = 0x2278 ∧
      Kept s t ∧ Ranks t j v := by
  obtain ⟨t,e,pt,ra,keep,x8,x9,x10,x11,x12⟩ := callDiv p
  obtain ⟨pos,left,_⟩ := bounds h
  have hw : s.getReg .x15 = BitVec.ofNat 64 (count 10 (435-j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,← div,Nat.mod_eq_of_lt (s.getReg .x15).isLt]
  obtain ⟨u,k,c,_,cost,f,link,q,_,r,regs,mem⟩ :=
    Alias29.Images.Startup.divmod128_64_spec divAt t pt _ _ _ pos
      (right_bound _) x10 x11 (x12.trans hw)
  have val : (s.getReg .x11).toNat + (s.getReg .x12).toNat * 2^64 = v := by
    rw [Nat.add_comm]; exact row.index
  have fit := (s.getMem (ptr 11 j)).isLt
  rw [row.tab _ (by decide) _ hj] at fit
  rw [val,Nat.mod_eq_of_lt (left.trans fit)] at q
  rw [val] at r
  rw [ra] at link
  exact ⟨_,_,_,e.trans f,by omega,link,
    keep.trans ⟨regs _ (by decide),regs _ (by decide),mem⟩,
    ⟨(regs _ (by decide)).trans (x8.trans row.left),
     (regs _ (by decide)).trans (x9.trans row.right),q,r⟩⟩

#print axioms splitDiv

/-! The two calls to the same digit routine. The left call must preserve
the right pointer, the saved remainder and the table for the right call. -/

open Uniform2752.Rank (half)

private theorem callLeft (p : s.pc = 0x2278) :
    ∃ t, Steps program s 5 5 t ∧ t.pc = 0x20b0 ∧ t.getReg .x1 = 0x228c ∧
      Kept s t ∧ t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x8 ∧
      t.getReg .x13 = 0x42000 ∧ t.getReg .x14 = 11 ∧
      t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x9 = s.getReg .x9 := by
  have e := symRun_reloc prepareLeft rfl (at_region 0x2278 4 (by decide) (by decide)
    (by decide)) s p True.intro
  have h := at_region 0x2288 1 (by decide) (by decide) (by decide)
  have f := Steps.of_jal_ra (off := 0x1ffe28#21)
    ((h.fetch (prepareLeft.res.st.toState s 0x2288) rfl).trans rfl)
  have jump : (0x2288:Word) + signExtend21 0x1ffe28#21 = 0x20b0 := by decide +kernel
  exact ⟨_,e.trans f,jump,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem callRight (p : s.pc = 0x228c) :
    ∃ t, Steps program s 4 4 t ∧ t.pc = 0x20b0 ∧ t.getReg .x1 = 0x229c ∧
      Kept s t ∧ t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧
      t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = 10 := by
  have e := symRun_reloc prepareRight rfl (at_region 0x228c 3 (by decide)
    (by decide) (by decide)) s p True.intro
  have h := at_region 0x2298 1 (by decide) (by decide) (by decide)
  have f := Steps.of_jal_ra (off := 0x1ffe18#21)
    ((h.fetch (prepareRight.res.st.toState s 0x2298) rfl).trans rfl)
  have jump : (0x2298:Word) + signExtend21 0x1ffe18#21 = 0x20b0 := by decide +kernel
  exact ⟨_,e.trans f,jump,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl⟩

def digits (j v : Nat) : Fin (11+10) → Nat :=
  let q := count 10 (435-j)
  Fin.append (half (fun _ : Fin 11 => 54) j (v/q))
    (half (fun _ : Fin 10 => 54) (435-j) (v%q))

def Output (t : MachineState) (d : Fin (11+10) → Nat) : Prop :=
  ∀ i, (t.getMem (BitVec.ofNat 64 (0x42000 + i.val*8))).toNat = d i

structure Filled (s t : MachineState) : Prop where
  pc : t.pc = 0x229c
  returnPC : t.getReg .x1 = 0x229c
  frame : t.getReg .x2 = s.getReg .x2
  link : t.getReg .x31 = s.getReg .x31
  finish : t.getReg .x13 = 0x420a8
  remaining : t.getReg .x14 = 0
  mem : ∀ a : Word, a.toNat < 0x42000 ∨ 0x420a8 ≤ a.toNat → t.getMem a = s.getMem a

theorem calls (body : Half) (p : s.pc = 0x2278) (tab : Table s)
    (regs : Ranks s j v) (hj : j ≤ 435) (lt : v < block j) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 2398 ∧ Filled s t ∧ Output t (digits j v) := by
  obtain ⟨_,l,r⟩ := bounds lt
  obtain ⟨t,e,pt,rt,a,b10,b11,b13,b14,b19,b9⟩ := callLeft p
  obtain ⟨u,k,c,f,lf,pu,uu,_,left,mem,reg⟩ :=
    body t 11 j _ 0x42000 (by decide) (by decide) hj l (by decide) (by decide)
      (by decide) (a.table tab) pt (b10.trans regs.quo) (b11.trans regs.left)
      b13 b14 (by rw [rt]; decide)
  have table : Table u := by
    intro n hn i hi
    rw [mem _ (Or.inl (by rw [ptr_nat hn hi]; omega)),a.mem]
    exact tab n hn i hi
  obtain ⟨w,g,pw,rw',b,d10,d11,d13,d14⟩ := callRight (pu.trans rt)
  obtain ⟨x,k',c',h,lh,px,xx,fin,right,mem',reg'⟩ :=
    body w 10 (435-j) _ 0x42058 (by decide) (by decide) (by omega) r
      (by decide) (by decide) (by decide) (b.table table) pw
      (d10.trans ((reg .x19 (by decide)).trans (b19.trans regs.rem)))
      (d11.trans ((reg .x9 (by decide)).trans (b9.trans regs.right)))
      (d13.trans uu) d14 (by rw [rw']; decide)
  refine ⟨_,_,_,((e.trans f).trans g).trans h,by omega,
    ⟨px.trans rw',(reg' _ (by decide)).trans rw',?_,?_,xx,fin,?_⟩,?_⟩
  · rw [reg' _ (by decide),b.frame,reg _ (by decide),a.frame]
  · rw [reg' _ (by decide),b.link,reg _ (by decide),a.link]
  · intro z hz
    rw [mem' _ (by omega),b.mem,mem _ (by omega),a.mem]
  · intro i
    unfold digits
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Fin.val_castAdd,mem' _ (Or.inl (by
        rw [BitVec.toNat_ofNat]; omega)),b.mem]
      exact left i
    | right i =>
      rw [Fin.append_right, Fin.val_natAdd,
        show 0x42000 + (11+i.val)*8 = 0x42058+i.val*8 by omega]
      exact right i

#print axioms calls

end Alias29.U2752.Signer.OfferZero
end
section

/-! Decode the cutoff and carry branches. A miss returns zero to the caller,
a hit falls through with both limbs of the exact unrank index. -/
namespace Alias29.U2752.Signer.OfferZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open Uniform2752.CountScreen
open Uniform2753.CountScreen.Rates (hits)
variable {s t u : MachineState} {pc : Word} {n : Nat}

def Match (s : MachineState) : Prop :=
  (input s).toNat < Draw.cutoff 0 ∧
    quotient s % newCT 0 = (s.getMem 0x18f0).toNat

private theorem threshold (p : s.pc = 0x21ec) :
    ∃ t, Steps program s 5 5 t ∧ (t.pc =
      if (s.getReg .x6).toNat < hits * newCT 0 then 0x2200 else 0x2214) ∧
      Saved s t ∧ pair t = pair s ∧ t.getReg .x6 = s.getReg .x6 := by
  have h := symRun_reloc cutoff rfl (at_region 0x21ec 5 (by decide)
    (by decide) (by decide)) s p True.intro
  refine ⟨_,h,?_,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl⟩
  change (if !(s.getReg .x6).ult (BitVec.ofNat 64 (hits * newCT 0)) then (4136:Word)
    else 4116) + (0x21ec-0x1000) = _
  have e : (BitVec.ofNat 64 (hits * newCT 0)).toNat = hits * newCT 0 := by decide
  by_cases lt : (s.getReg .x6).toNat < hits * newCT 0 <;>
    simp only [BitVec.ult,e,lt,decide_true,decide_false,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false] <;> rfl

private theorem target (p : s.pc = 0x2200) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps program s 5 8 t ∧ (t.pc =
      if (s.getReg .x6).toNat % newCT 0 = (s.getMem 0x18f0).toNat
      then 0x221c else 0x2214) ∧ Saved s t ∧ pair t = pair s := by
  have h := symRun_reloc carry rfl (at_region 0x2200 5 (by decide)
    (by decide) (by decide)) s p (by
      simp only [Result.obligs, carry.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
      decide)
  refine ⟨_,h,?_,⟨rfl,rfl,fun _ => rfl⟩,rfl⟩
  change (if rv64_remu (s.getReg .x6) 54398 == s.getMem (s.getReg .x2 + 32)
    then (4124:Word) else 4116) + (0x2200-0x1000) = _
  have e : (rv64_remu (s.getReg .x6) 54398).toNat =
      (s.getReg .x6).toNat % newCT 0 := BitVec.toNat_umod
  simp only [base,show (0x18d0:Word)+32 = 0x18f0 from rfl,beq_iff_eq,
    ← BitVec.toNat_inj,e]
  split <;> rfl

private theorem miss (p : s.pc = 0x2214) :
    ∃ t, Steps program s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Saved s t ∧ t.getReg .x10 = 0 := by
  have h := at_region 0x2214 2 (by decide) (by decide) (by decide)
  have f : fetch program s = some (.base (.ADDI .x10 .x0 0)) := (h.fetch s p).trans rfl
  have a : Steps program s 1 1 ((s.setReg .x10 0).setPC (s.pc + 4)) :=
    .step f rfl (.refl _)
  have b := Steps.of_ret h 1 rfl ((s.setReg .x10 0).setPC (s.pc + 4)) (by
    change s.pc + 4 = _; rw [p]; rfl)
  exact ⟨_,a.trans b,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl⟩

theorem gate (p : s.pc = 0x2134) (src : s.getReg .x12 = 0x4040)
    (base : s.getReg .x2 = 0x18d0) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 73 ∧ Saved s t ∧
      ((¬Match s ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0) ∨
       (Match s ∧ t.pc = 0x221c ∧ pair t = rank s)) := by
  obtain ⟨t,d,c,e,le,pc,a,q,r⟩ := divide p src
  obtain ⟨u,f,p',b,r',q'⟩ := threshold pc
  have cond : quotient s < hits * newCT 0 ↔ (input s).toNat < Draw.cutoff 0 :=
    Nat.div_lt_iff_lt_mul (Draw.widths 0 (by decide)).1
  rw [q,if_congr cond rfl rfl] at p'
  have keep := a.trans b
  split at p'
  · rename_i lt
    obtain ⟨v,g,pv,y,vr⟩ := target p' (keep.frame.trans base)
    rw [q',q,keep.mem] at pv
    have hand := keep.trans y
    split at pv
    · rename_i eq
      exact ⟨_,_,_,(e.trans f).trans g,by omega,hand,
        Or.inr ⟨⟨lt,eq⟩,pv,vr.trans (r'.trans r)⟩⟩
    · rename_i ne
      obtain ⟨w,j,ww,save,zero⟩ := miss pv
      rw [hand.link] at ww
      exact ⟨_,_,_,((e.trans f).trans g).trans j,by omega,hand.trans save,
        Or.inl ⟨fun hm => ne hm.2,ww,zero⟩⟩
  · rename_i bad
    obtain ⟨w,j,ww,save,zero⟩ := miss p'
    rw [keep.link] at ww
    exact ⟨_,_,_,(e.trans f).trans j,by omega,keep.trans save,
      Or.inl ⟨fun hm => bad hm.1,ww,zero⟩⟩

#print axioms gate

/-! HT0 signer offer from the first HASH answer to a miss return or to
the screen entry, with the actual 21 digits in memory. -/

open Uniform2752.CountScreen

variable {r : Nat}

theorem digits_eq (r : Nat) :
    digits (selected r).1 (selected r).2 = unrank (layer 0) r := by
  unfold unrank
  rw [widths_zero]
  rfl

theorem decoded (body : Half) (p : s.pc = 0x221c) (tab : Table s)
    (v : pair s = r) (h : r < newNX 0) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 3074 + 20*(selected r).1 ∧
      Filled (s.setReg .x31 (s.getReg .x1)) t ∧ Output t (unrank (layer 0) r) := by
  obtain ⟨u,e,pu,row,link,base,mem⟩ := start p tab
  rw [v] at row
  obtain ⟨w,_,_,f,le,pw,a,endRow,div⟩ := search pu row h
  obtain ⟨hj,lt,_⟩ := selected_spec h
  obtain ⟨x,_,_,g,lg,px,b,regs⟩ := splitDiv pw endRow div hj lt
  have keep := a.trans b
  obtain ⟨t,_,_,j,lj,z,out⟩ := calls body px (keep.table row.tab) regs hj lt
  rw [digits_eq] at out
  exact ⟨_,_,_,((e.trans f).trans g).trans j,by omega,
    ⟨z.pc,z.returnPC,z.frame.trans (keep.frame.trans base),
      z.link.trans (keep.link.trans link),z.finish,z.remaining,
      fun i hi => (z.mem i hi).trans ((keep.mem i).trans (mem i))⟩,out⟩

/-- Tie the answer words to the argument of the reference draw. -/
theorem reply {a : BitVec 256} (stored : ∀ j : Nat, j < 4 →
    s.getMem (BitVec.ofNat 64 (0x4040 + 8*j)) = a.extractLsb' (64*j) 64) :
    input s = Draw.read a := by
  exact congrArg₂ (fun l m => Draw.assemble l m (s.getMem 0x4050))
    (stored 0 (by decide)) (stored 1 (by decide)) |>.trans
      (congrArg (Draw.assemble (a.extractLsb' 0 64) (a.extractLsb' 64 64))
        (stored 2 (by decide)))

/-- Reaching the screen agrees with the cutoff and carry of the
reference decoder. The branching decision does not inspect the rank. -/
theorem match_iff (s : MachineState) :
    Match s ↔ ∃ e, Draw.decode 0 (input s) = some e ∧
      e.carry = (s.getMem 0x18f0).toNat ∧ e.index = rank s ∧
      e.word = unrank (layer 0) (rank s) := by
  rw [Draw.decode_eq (by decide)]
  by_cases hc : (input s).toNat < Draw.cutoff 0
  · simp [Match,hc,quotient,rank]
  · simp [Match,hc]

theorem run (body : Half) (p : s.pc = 0x2134) (src : s.getReg .x12 = 0x4040)
    (base : s.getReg .x2 = 0x18d0) (tab : Table s) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 11847 ∧ t.getReg .x2 = 0x18d0 ∧
      ((¬Match s ∧ c ≤ 73 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x10 = 0 ∧
        (∀ a, t.getMem a = s.getMem a)) ∨
       (Match s ∧ c ≤ 3147 + 20*(selected (rank s)).1 ∧
        Filled (s.setReg .x31 (s.getReg .x1)) t ∧
        Output t (unrank (layer 0) (rank s)))) := by
  obtain ⟨u,d,c,e,le,keep,miss|hit⟩ := gate p src base
  · exact ⟨_,_,_,e,by omega,keep.frame.trans base,Or.inl
      ⟨miss.1,le,miss.2.1,keep.link,miss.2.2,keep.mem⟩⟩
  have hu : Table u := by
    intro k hk i hi
    rw [keep.mem]
    exact tab k hk i hi
  have small : rank s < newNX 0 := Nat.mod_lt _ (Draw.widths 0 (by decide)).1
  have bound := (selected_spec small).1
  obtain ⟨t,k,m,f,lf,z,out⟩ := decoded body hit.2.1 hu hit.2.2 small
  have x2 : t.getReg .x2 = s.getReg .x2 :=
    (show t.getReg .x2 = u.getReg .x2 from z.frame).trans keep.frame
  have x31 : t.getReg .x31 = s.getReg .x1 :=
    (show t.getReg .x31 = u.getReg .x1 from z.link).trans keep.link
  exact ⟨_,_,_,e.trans f,by omega,x2.trans base,Or.inr ⟨hit.1,by omega,
    ⟨z.pc,z.returnPC,x2,x31,z.finish,z.remaining,
      fun a ha => (z.mem a ha).trans (keep.mem a)⟩,out⟩⟩

/-- Apply the verified shared decoder to both halves. -/
theorem execute (p : s.pc = 0x2134) (src : s.getReg .x12 = 0x4040)
    (base : s.getReg .x2 = 0x18d0) (tab : Table s) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 11847 ∧ t.getReg .x2 = 0x18d0 ∧
      ((¬Match s ∧ c ≤ 73 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x10 = 0 ∧
        (∀ a, t.getMem a = s.getMem a)) ∨
       (Match s ∧ c ≤ 3147 + 20*(selected (rank s)).1 ∧
        Filled (s.setReg .x31 (s.getReg .x1)) t ∧
        Output t (unrank (layer 0) (rank s)))) :=
  run HalfDecode.decode p src base tab

#print axioms execute
#print axioms run
#print axioms reply
#print axioms match_iff

end Alias29.U2752.Signer.OfferZero
end
