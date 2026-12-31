import VerifierFixed2752
import VerifierPathLoop2752
import VerifierWireFixed2752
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
theorem stride_eq (i : Nat) : FixedLoop.stride i = FixedWire.stride i := rfl
theorem outputs (d : FixedLoop.Done s t input m) : FixedWire.Outputs t input.2.2 := by
 intro i
 unfold FixedWire.value
 rw [← stride_eq]
 exact d.records i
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
#print axioms stride_eq
#print axioms outputs
#print axioms ready
#print axioms records
#print axioms path_price
#print axioms path_steps
#print axioms retain
#print axioms advance
#print axioms reject
end Alias29.U2752.Verifier.Unpack
