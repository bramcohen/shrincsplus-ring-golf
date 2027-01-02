import VerifierFixed2752
import VerifierPathLoop2752
import VerifierWireFixed2752

/-! Both unpack loops of the 2,752-byte image on the same input.
A successful parser supplies the typed records at the first ring instruction.
A nonzero residual gives a timed rejecting HALT. -/
namespace Alias29.U2752.Verifier.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OracleComp
open Uniform2752.Digest (Accepted good)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 25000

variable {s t u y : MachineState} {input : ShrincsGolf.Input size .verify}
  {a : Accepted} {m r : Nat} {k : Fin 4} {sig : Wire.Sig2752 k}

/-- The executable and wire proofs use the same product at every prefix. -/
theorem stride_eq (i : Nat) : FixedLoop.stride i = FixedWire.stride i := rfl

theorem dividend_eq (b : Bytes 2752) (i : Nat) :
    FixedLoop.dividend b i = FixedWire.dividend b i := by
  rw [FixedLoop.dividend, stride_eq, FixedWire.dividend]

theorem outputs (d : FixedLoop.Done s t input m) : FixedWire.Outputs t input.2.2 := by
  intro i
  unfold FixedWire.value
  rw [← stride_eq]
  exact d.records i

/-- Recognize a failed wire parse using the loop's actual last dividend. -/
theorem invalid (k : Fin 4) (b : Bytes 2752) :
    Wire.unpack k b = none ↔ FixedWire.pathProduct k ≤ FixedLoop.dividend b 143 := by
  rw [dividend_eq, FixedWire.invalid]

/-- Construct the path loop entry directly at the fixed loop exit. -/
theorem ready (e : RingDigits.AtUnpack u s a) (d : FixedLoop.Done s t input m) :
    PathLoop.Entry t (Descriptors.profileIndex a) input.2.2 m ∧
      FixedWire.Outputs t input.2.2 := by
  obtain ⟨pc,tables,buf,active,ptr,stored⟩ := d.path e
  exact ⟨⟨pc,ptr,stored,tables,buf,active⟩,outputs d⟩

structure Records (s : MachineState) {k : Fin 4} (w : Wire.Sig2752 k) : Prop where
  fixed : FixedWire.Fields s w
  path : ∀ i : Fin 36, Combine.record s (Combine.slot 0x5000 i.val) =
      (Wire.fields w).getD (144+i.val) 0 ∧
      s.getMem (Combine.slot 0x5000 i.val + 24) = BitVec.ofNat 64 (Wire.pathMod k i)

theorem records {b : Bytes 2752} (o : FixedWire.Outputs t b)
    (p : PathLoop.Complete t y k b r) (parsed : Wire.unpack k b = some sig) :
    Records y sig := by
  have kept : FixedWire.Outputs y b :=
    o.keep (fun addr lo hi => p.frame addr (by omega) (by omega))
  exact ⟨kept.unpacked parsed,p.fields parsed⟩

/-- The last fixed division leaves at most 19 limbs. This reduces
the path cost even for an out-of-range encoding. -/
theorem path_price (k : Fin 4) (b : Bytes 2752) (hm : m ≤ 18) :
    PathLoop.cost k b m 36 ≤ 11804 := by
  have e := PathLoop.cost_le k b m 36
  rw [show ((List.range 36).map PathLoop.tail).sum = 1256 by decide +kernel] at e
  omega

private theorem steps_le (k : Fin 4) (b : Bytes 2752) (hm : m ≤ 18) (i : Nat) :
    PathLoop.steps k b m i ≤ i * 179 + ((List.range i).map PathLoop.tail).sum := by
  induction i with
  | zero => simp [PathLoop.steps, PathLoop.bill]
  | succ i ih =>
    have bound := PathLoop.index_le k b m i
    have fee : FirstDivide.instructions (PathLoop.index k b m i)
        (PathLoop.high k b (i+1)) ≤ 179 := by
      unfold FirstDivide.instructions FirstDivide.trimCost
      split_ifs <;> omega
    rw [PathLoop.steps, PathLoop.bill, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Nat.succ_mul]
    unfold PathLoop.steps at ih
    omega

theorem path_steps (k : Fin 4) (b : Bytes 2752) (hm : m ≤ 18) :
    PathLoop.steps k b m 36 ≤ 7700 := by
  have e := steps_le k b hm 36
  rw [show ((List.range 36).map PathLoop.tail).sum = 1256 by decide +kernel] at e
  exact e

/-- Readback at the ring instruction. The low memory words come from
the same digest computation as the selected profile. -/
structure RingEntry (z y : MachineState) (inp : ShrincsGolf.Input size .verify)
    (a : Accepted) (w : Wire.Sig2752 (Descriptors.profileIndex a)) : Prop where
  pc : y.pc = 6496
  inputs : readInputs .verify y = inp
  records : Records y w
  zero : y.getReg .x26 = 0
  bank : RankFront.Loaded y
  data : ∀ p : Word, base ≤ p.toNat → y.getMem p = z.getMem p
  ring : ∃ u s, RingDigits.AtUnpack u s a ∧
    ∀ p : Word, p.toNat < 0x2000 → y.getMem p = s.getMem p

variable {z : MachineState} {w : Wire.Sig2752 (Descriptors.profileIndex a)}

theorem retain (e : RingDigits.AtUnpack u s a) (d : FixedLoop.Done s t input m)
    (bank : RankFront.Loaded t) (table : ∀ p : Word, base ≤ p.toNat → t.getMem p = z.getMem p)
    (p : PathLoop.Complete t y (Descriptors.profileIndex a) input.2.2 r)
    (parsed : Wire.unpack (Descriptors.profileIndex a) input.2.2 = some w) :
    RingEntry z y input a w := by
  refine ⟨p.pc,VerifyDigest.retain d.inputs ?_,records (ready e d).2 p parsed,p.zero,
    bank.keep ?_,?_,u,s,e,?_⟩
  · intro addr _ hi
    exact p.frame addr (by omega) (by omega)
  · intro addr lo _
    unfold RankFront.start at lo
    exact p.frame addr (by omega) (by omega)
  · intro addr hi
    apply Eq.trans _ (table addr hi)
    unfold base at hi
    exact p.frame addr (by omega) (by omega)
  · intro addr hi
    exact (p.frame addr (by omega) (by omega)).trans (d.frame addr (by omega) (by omega))

/-- Stop at PC 6496 with the records of the selected profile. The
continuation has the remaining fuel and uses the original answer function. -/
theorem advance (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input, g⟩
    let k := Descriptors.profileIndex a
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 k, Wire.unpack k input.2.2 = some w →
      ∃ y i j, RingEntry z y input a w ∧ i ≤ 61021 ∧ j ≤ 96016 ∧
        ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) z) =
          (evalWithAnswerFn h (Riscv.execute image fuel y)).charge j 1 := by
  intro a k z w ok
  obtain ⟨u,s,t,m,i,j,e,d,bank,data,hi,hj,run⟩ := FixedLoop.fromInput kg sg input h g
  have entry := (ready e d).1
  obtain ⟨y,loop,result⟩ := entry.advance (by rw [ok]; simp)
  have it := path_steps k input.2.2 d.bound
  have ct := path_price k input.2.2 d.bound
  refine ⟨y,8 + PathLoop.steps k input.2.2 m 36 + 1 + i,
    j + (11 + PathLoop.cost k input.2.2 m 36 + 1),
    retain e d bank data result ok,by omega,by omega,?_⟩
  intro fuel
  have full := run (fuel + (8 + PathLoop.steps k input.2.2 m 36 + 1))
  rw [loop.execute,evalWithAnswerFn_map,charge_charge] at full
  rw [← Nat.add_assoc fuel _ i]
  exact full

/-- A nonzero residual reaches the failure ECALL. -/
theorem reject (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input, g⟩
    let k := Descriptors.profileIndex a
    let z := initialState (submission kg sg image) .verify input
    Wire.unpack k input.2.2 = none →
      ∃ (y : MachineState) (i j : Nat), y.pc = 6492 ∧ y.getReg .x10 = 1 ∧ i ≤ 61024 ∧ j ≤ 96019 ∧
        ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) z) =
          ⟨.failure,y,j,1⟩ := by
  intro a k z bad
  obtain ⟨u,s,t,m,i,j,e,d,_,_,hi,hj,run⟩ := FixedLoop.fromInput kg sg input h g
  obtain ⟨y,pc,status,halt⟩ := (ready e d).1.reject bad
  have it := path_steps k input.2.2 d.bound
  have ct := path_price k input.2.2 d.bound
  refine ⟨y,8 + PathLoop.steps k input.2.2 m 36 + 4 + i,
    j + (11 + PathLoop.cost k input.2.2 m 36 + 4),
    pc,status,by omega,by omega,?_⟩
  intro fuel
  have full := run (fuel + (8 + PathLoop.steps k input.2.2 m 36 + 4))
  rw [halt,evalWithAnswerFn_pure] at full
  rw [← Nat.add_assoc fuel _ i]
  exact full

/-- Both early failures in the official verifier return no result.
After the digest test only the selected profile has to fail parsing. -/
theorem rejected (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (bad : ∀ g : good (Locate.answer h input),
      Wire.unpack (Descriptors.profileIndex ⟨Locate.answer h input, g⟩) input.2.2 = none) :
    ∃ j, j ≤ 96019 ∧
      evalWithAnswerFn h ((submission kg sg image).run .verify input) = ⟨none,j,1⟩ := by
  by_cases g : good (Locate.answer h input)
  · obtain ⟨y,i,j,_,_,hi,hj,run⟩ := reject kg sg input h g (bad g)
    refine ⟨j,hj,?_⟩
    have bound := hi.trans (by decide : 61024 ≤ CYCLE_LIMIT)
    have done := run (CYCLE_LIMIT-i)
    rw [Nat.sub_add_cancel bound] at done
    change evalWithAnswerFn h (Riscv.execute ((submission kg sg image).image .verify)
      CYCLE_LIMIT (initialState (submission kg sg image) .verify input)) = _ at done
    simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure,done]
    rfl
  · exact ⟨219,by decide,Locate.rejected kg sg input h g⟩

end Alias29.U2752.Verifier.Unpack
