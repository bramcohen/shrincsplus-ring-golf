import SignLogA5Projected2752
import SignLogA5Triples2752
import SignLogRingEntry2752

/-! Normalized coordinates and seed at the lower tree.
See SignLogA5TreeEntry2752.md. The profile computations below follow
the private helpers in SignLogAttached2752. -/
namespace Alias29.U2752.Signer.Scan.Stores.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {t u : MachineState} {p : Place} {a : BitVec 256}

private theorem coordinates (d : MachineState) :
    let v := Fields.suffix0 0x16dc d
    v.getMem 4336 = d.getReg .x16 ∧ v.getMem 4344 = d.getReg .x13 ∧
      v.getMem 4352 = d.getReg .x12 ∧ v.getMem 4328 = d.getMem 4160 &&& 511 ∧
    v.getMem 4320 = packCoords (d.getMem 4160 &&& 511) (d.getReg .x16) (d.getReg .x13) (d.getReg .x12) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩


private theorem profile_writes (base : u.getReg .x2 = 0x18d0)
    (col : u.getMem 4336 = BitVec.ofNat 64 p.2.1.val)
    (row : u.getMem 4352 = BitVec.ofNat 64 p.2.2.2.val) :
    (profile.res.toState u).getMem 0x1900 = BitVec.ofNat 64 (profileNumber p) ∧
      (profile.res.toState u).getMem 0x1908 = 0x710e0 := by
  simp only [Result.toState_getMem, profile.res, memEval, Addr.eval, E.eval, BinOp.eval, base]
  change (((if BitVec.ult (u.getMem 4336) 960 then 1#64 else 0) ^^^ 1) |||
    (((if BitVec.ult (u.getMem 4352) 312 then 1#64 else 0) ^^^ 1) <<< (1 : Nat))) =
    BitVec.ofNat 64 (profileNumber p) ∧ (0x710e0 : Word) = 0x710e0
  simp only [col, row, profileNumber, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    show (960 : Word).toNat = 960 from rfl, show (312 : Word).toNat = 312 from rfl,
    Nat.mod_eq_of_lt (by omega : p.2.1.val < 2^64),
    Nat.mod_eq_of_lt (by omega : p.2.2.2.val < 2^64)]
  split_ifs <;> exact ⟨rfl, trivial⟩

private theorem finish_profile (base : u.getReg .x2 = 0x18d0)
    (first : u.getMem 4328 = BitVec.ofNat 64 p.1.val)
    (col : u.getMem 4336 = BitVec.ofNat 64 p.2.1.val)
    (slot : u.getMem 4344 = BitVec.ofNat 64 p.2.2.1.val)
    (row : u.getMem 4352 = BitVec.ofNat 64 p.2.2.2.val)
    (packed : u.getMem 4320 = packCoords (BitVec.ofNat 64 p.1.val) (BitVec.ofNat 64 p.2.1.val)
      (BitVec.ofNat 64 p.2.2.1.val) (BitVec.ofNat 64 p.2.2.2.val)) :
    Decoded (profile.res.toState u) p := by
  obtain ⟨number, cursor⟩ := profile_writes (p := p) base col row
  refine ⟨?_, ?_, ?_, ?_, ?_, number, cursor⟩
  all_goals simp only [Result.toState_getMem, profile.res, memEval, Addr.eval, E.eval, base]
  · exact first
  · exact col
  · exact slot
  · exact row
  · exact packed

private theorem decoded_body (base : t.getReg .x2 = 0x18d0) (args : Arguments t a p)
    (first : t.getMem 4160 &&& 511 = BitVec.ofNat 64 p.1.val) :
    Decoded (profile.res.toState (Fields.suffix0 0x16dc t)) p := by
  obtain ⟨col, slot, row, low, packed⟩ := coordinates t
  rw [first, args.column, args.slot, args.row] at packed
  exact finish_profile (u := Fields.suffix0 0x16dc t) (p := p) base
    (low.trans first) (col.trans args.column) (slot.trans args.slot) (row.trans args.row) packed

theorem synthetic (v : MachineState) (p : Place) :
    Decoded (SignerLog.Scan.TargetStages.decode
      (SignerLog.Scan.TargetStages.pay v 0 (BitVec.ofNat 256 p.1.val) p)) p := by
  let a := BitVec.ofNat 256 p.1.val
  let s := SignerLog.Scan.TargetStages.pay v 0 a p
  obtain ⟨args,digest⟩ := SignerLog.Scan.TargetStages.pay_args v 0 a p
  have base : s.getReg .x2 = 0x18d0 := rfl
  have raw : (pay.res.toState (save.res.toState s)).getMem 4160 = s.getMem 4160 := by
    simp only [Result.toState_getMem, Result.toState_getReg, save.res, pay.res,
      memEval, Addr.eval, E.eval, RegFile.get, BinOp.eval, base]
    rfl
  refine decoded_body (a := a) (t := pay.res.toState (save.res.toState s)) base ?_ ?_
  · exact ⟨⟨args.row,args.slot⟩,args.valid,args.token,args.column⟩
  · rw [raw,show s.getMem 4160 = a.extractLsb' 0 64 from digest]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.extractLsb'_toNat]
    change ((a.toNat % 2^64) &&& 511) = p.1.val % 2^64
    rw [Nat.and_two_pow_sub_one_eq_mod _ 9]
    have := p.1.isLt
    unfold a
    rw [BitVec.toNat_ofNat]
    omega

#print axioms synthetic
end Alias29.U2752.Signer.Scan.Stores.A5

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (shift)
open Uniform2752.Digest (Place)
open LowerLeaf (seedWords)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {x : Paid} {s d w u : MachineState} {l : Layer} {y : ℕ} {p : Place}

theorem shifted (p : Place) (l : Layer) (z : Place) (which : z = baseAt p l ∨ z = chosenAt p l) :
    Keys.pos z / 2^(shift l) = Keys.pos p / 2^(shift l) := by
  have := p.1.isLt
  have := p.2.1.isLt
  have := p.2.2.1.isLt
  rcases which with rfl|rfl <;> cases l <;>
    simp only [baseAt,chosenAt,Keys.pos,shift,Fin.val_zero] <;> omega

theorem Entry.treeWord (entry : Entry x d w l y u s)
    (which : p = baseAt x.p l ∨ p = chosenAt x.p l) :
    s.getReg .x11 =
      (decode (pay x.v 0 (BitVec.ofNat 256 p.1.val) p)).getMem 4320 >>> shift l := by
  rw [entry.req.treeIndex,entry.req.fields 4320 (by unfold Attached.Route.Fields; decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,packed_pos entry.req.coords,
    packed_pos (Stores.A5.synthetic x.v p),Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  exact (shifted _ _ _ which).symm

theorem Entry.seed (entry : Entry x d w l y u s) (p : Place) :
    seedWords s = seedWords (decode (pay x.v 0 (BitVec.ofNat 256 p.1.val) p)) := by
  let a := BitVec.ofNat 256 p.1.val
  have same (q : Word) (hq : q = 16 ∨ q = 24) :
      (decode (pay x.v 0 a p)).getMem q = s.getMem q := by
    rw [entry.req.extra q (.inl (.inr (.inl hq))),x.scan.carry.seed q hq]
    refine Eq.trans (Stores.attached_frame' (t := pay x.v 0 a p) rfl rfl
      (paid_decode x.v 0 a p).1 q ?_) ?_
    · rcases hq with rfl|rfl <;> unfold Stores.Unwritten Alias29.Images.Fields.Outside <;> decide
    · exact (show (pay x.v 0 a p).getMem q = x.v.getMem q by rcases hq with rfl|rfl <;> rfl).trans
        (x.front.seed q hq)
  unfold seedWords
  exact congrArg₂ (fun (b c : Word) => b ++ c) (same 24 (.inr rfl)).symm (same 16 (.inl rfl)).symm

#print axioms shifted
#print axioms Entry.treeWord
#print axioms Entry.seed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
