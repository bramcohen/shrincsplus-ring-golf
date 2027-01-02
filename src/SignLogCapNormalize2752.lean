import SignLogOwnerRing2752
import SignLogHT3Path2752
import SignLogCapState2752
import SignLogHeadRequest2752

/-! See docs/reduction/SignLogCapNormalize2752.md. -/
set_option autoImplicit false
namespace Alias29.U2752.Signer.Scan.Stores.Normalized
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Contest Alias29.SignRetry Alias29.Images
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.U2752.SignerLog.History (im)
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u : MachineState} {h : Hash} {n k : ℕ}
  {mark : Mark} {p : Place} {a : BitVec 256} {inv : Invariant} {st : St}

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

theorem zero_first (base : t.getReg .x2 = 0x18d0) (args : Arguments t a p)
    (low : t.getMem 4160 &&& 511 = BitVec.ofNat 64 p.1.val) :
    Decoded (profile.res.toState (Fields.suffix0 0x16dc (pay.res.toState (save.res.toState t)))) p := by
  have raw : (pay.res.toState (save.res.toState t)).getMem 4160 = t.getMem 4160 := by
    simp only [Result.toState_getMem, Result.toState_getReg, save.res, pay.res,
      memEval, Addr.eval, E.eval, RegFile.get, BinOp.eval, base]
    rfl
  refine decoded_body (a := a) (t := pay.res.toState (save.res.toState t)) base ?_ ?_
  · exact ⟨⟨args.row,args.slot⟩,args.valid,args.token,args.column⟩
  · rw [raw,low]

#print axioms coordinates
#print axioms profile_writes
#print axioms finish_profile
#print axioms decoded_body
#print axioms zero_first
end Alias29.U2752.Signer.Scan.Stores.Normalized

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Place)
open Stores.Menu (High)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def canonical (v : MachineState) (p : Place) := decode (pay v 0 (BitVec.ofNat 256 p.1.val) p)

theorem canonical_coords (v : MachineState) (p : Place) (zero : p.1.val = 0) :
    Stores.Decoded (canonical v p) p := by
  obtain ⟨args,raw⟩ := pay_args v 0 (BitVec.ofNat 256 p.1.val) p
  refine Stores.Normalized.zero_first (t := pay v 0 (BitVec.ofNat 256 p.1.val) p) rfl args ?_
  rw [raw,zero]
  rfl

private theorem count_frame (v : MachineState) (p : Place) (x : Word) (hx : CountCell x) :
    (canonical v p).getMem x = v.getMem x := by
  obtain ⟨low, upper⟩ := hx.bounds
  let a := BitVec.ofNat 256 p.1.val
  refine Eq.trans (Stores.attached_frame' (t := pay v 0 a p) rfl rfl
    (paid_decode v 0 a p).1 x ?_) ?_
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      first | exact absurd low (by decide) | exact absurd upper (by decide)
  · simp only [pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd low (by decide))]

private theorem before_install (d : MachineState) (target cursor : ℕ) (pc : Word)
    (p : Place) (params : Stores.Menu.Parameters (install d target cursor pc))
    (height : (install d target cursor pc).getMem 4376 = (Attached.Route.height p).value) :
    Stores.Menu.Parameters d ∧ d.getMem 4376 = (Attached.Route.height p).value := by
  refine ⟨params.keep ?_ rfl, height⟩
  intro x lo
  exact (install_above d target cursor pc x (by omega)).symm

-- SignLogOwnerReferenceCarry2752.md
theorem savedDecoded {v : MachineState} (input : ShrincsGolf.Input sub.sizes .sign)
    (high : High (initialState sub .sign input) v)
    (ix : v.getReg .x25 = 0) (paid : v.getMem 0x18d8 = 0)
    (tab : allCounts (Bitmap.mem v)) (p : Place) (dec : Stores.Decoded (canonical v p) p) :
    let d := canonical v p
    Attached.Route.Saved LogCap.extra d d p (2^25-1) 25 d ∧ allCounts (Bitmap.mem d) := by
  intro d
  let a := BitVec.ofNat 256 p.1.val
  let s := pay v 0 a p
  obtain ⟨t,run,_,_,base,row,pair,bit,count,used,_⟩ := Stores.to_attached' (s := s) rfl rfl
  have same : t = d := Stores.attached_eq' (s := s) rfl rfl run
  rw [same] at base row pair bit count used
  rw [legacy_initial input] at high
  obtain ⟨params,height,_⟩ := owner_parameters input high 0 a p 0
  unfold ownerStart at params height
  obtain ⟨menu,ht⟩ := before_install d _ _ _ p params height
  refine ⟨⟨⟨base,?_,?_,row,pair,bit,fun _ _ => rfl⟩,fun _ _ => rfl,fun _ _ => rfl,
    dec,ht,menu,?_⟩,tab.preserve (count_frame v p)⟩
  · rw [used]
    change (v.getMem 0x18d8 + 1).toNat + 25 = 26
    rw [paid]
    rfl
  · intro _
    rw [count]
    change v.getReg .x25 + 1 = _
    rw [ix]
    rfl
  · apply (PathData.loaded input).transfer
    intro x lo _
    exact (decode_above v 0 a p x (by omega)).trans (high x (by omega))

theorem canonical_saved {v : MachineState} (input : ShrincsGolf.Input sub.sizes .sign)
    (high : High (initialState sub .sign input) v)
    (ix : v.getReg .x25 = 0) (paid : v.getMem 0x18d8 = 0)
    (tab : allCounts (Bitmap.mem v)) (p : Place) (zero : p.1.val = 0) :
    let d := canonical v p
    Attached.Route.Saved LogCap.extra d d p (2^25-1) 25 d ∧ allCounts (Bitmap.mem d) :=
  savedDecoded input high ix paid tab p (canonical_coords v p zero)

#print axioms canonical_coords
#print axioms count_frame
#print axioms before_install
#print axioms savedDecoded
#print axioms canonical_saved
end
end Alias29.U2752.SignerLog.Scan.TargetStages
