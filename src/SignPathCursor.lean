import SignHT3Path
import SignOwnerPath
import SignHistoryAttached
import Alias29FieldMeta

/-! From the candidate's decoded coordinates to each cursor in the
descending path strip. HT1 and HT3 may each donate one slot to the
owner climb. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Uniform2752.Digest (Place)
open HT3 (word dst)
open Lower (Layer byLayer Pairs)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def profile (p : Place) : Fin 4 :=
  ⟨Stores.profileNumber p, by unfold Stores.profileNumber; split_ifs <;> decide⟩

def owner (k : Fin 4) : OwnerPath.Height :=
  if k.val = 0 then .h4 else if k.val = 3 then .h6 else .h5

def row (p : Place) (l : Layer) : Nat :=
  byLayer l p.2.2.1.val p.2.1.val p.1.val

/-- Counts exclude the four leaf siblings and the separate top HT3 sibling. -/
def topCount (k : Fin 4) := 7 - k.val/2
def count (k : Fin 4) (l : Layer) := byLayer l 8 (9 - k.val%2) 8
def start (k : Fin 4) (l : Layer) :=
  byLayer l (topCount k) (topCount k + 8) (topCount k + 8 + count k .ht1)
def ownerStart (k : Fin 4) := start k .ht0 + 8

variable {p : Place} {k : Fin 4} {l : Layer} {s t : MachineState}
  {a : BitVec 256} {ps : Pairs} {r : Nat} {h : OwnerPath.Height}

theorem decoded (d : Stores.Decoded s p) :
    s.getMem 0x1900 = word (profile p).val ∧ s.getMem 0x1908 = dst 0 ∧
      s.getMem 4352 = word p.2.2.2.val ∧ p.2.2.2.val < 412 ∧
      ∀ i, s.getMem (Lower.rowSlot i) = word (row p i) ∧ row p i < Lower.limit i := by
  refine ⟨d.number, d.cursor, d.row, p.2.2.2.isLt, ?_⟩
  intro i
  cases i
  · exact ⟨d.slot, p.2.2.1.isLt⟩
  · exact ⟨d.column, p.2.1.isLt⟩
  · exact ⟨d.first, p.1.isLt⟩

theorem top_count (p : Place) : HT3.top p.2.2.2.val - 1 = topCount (profile p) := by
  simp only [HT3.top, topCount, profile, Stores.profileNumber]
  split_ifs <;> rfl

theorem lower_count (p : Place) (l : Layer) :
    Lower.depth l (row p l) = count (profile p) l := by
  cases l
  · rfl
  · by_cases c : p.2.1.val < 960 <;> by_cases r : p.2.2.2.val < 312 <;>
      simp [Lower.depth, row, byLayer, count, profile, Stores.profileNumber, c, r]
  · rfl

theorem owner_height (p : Place) :
    Fields.height p.2.1.val p.2.2.2.val = OwnerPath.height (owner (profile p)) := by
  simp only [Fields.height, profile, Stores.profileNumber]
  split_ifs <;> rfl

theorem height_eq : ∀ k : Fin 4, OwnerPath.height (owner k) = 4 + k.val%2 + k.val/2 := by
  decide

theorem room (k : Fin 4) (l : Layer) : start k l + count k l ≤ 32 := by
  cases l <;> revert k <;> decide

theorem total : ∀ k : Fin 4, ownerStart k + OwnerPath.height (owner k) = 36 := by
  decide

theorem owner_room (k : Fin 4) : ownerStart k ≤ 32 := room k .ht0

/-- The decoder takes the owner index directly from the low digest limb. -/
def ownerRow (a : BitVec 256) (k : Fin 4) :=
  (a.extractLsb' 0 64).toNat / 2^29 % 2^OwnerPath.height (owner k)

theorem owner_bound (a : BitVec 256) (k : Fin 4) :
    ownerRow a k < 2^OwnerPath.height (owner k) :=
  Nat.mod_lt _ (by positivity)

private theorem decoder_view (u : MachineState) (base : u.getReg .x2 = 0x18d0) :
    let v := Stores.profile.res.toState (Fields.suffix0 0x16dc u)
    let w := Fields.width (u.getReg .x16) (u.getReg .x12)
    v.getMem 4376 = w ∧ v.getMem 4368 = Fields.headBits (u.getMem 4160) w := by
  have b : (Fields.suffix0 0x16dc u).getReg .x2 = 0x18d0 := base
  dsimp only
  simp only [Result.toState_getMem, Stores.profile.res, memEval, Addr.eval, E.eval, b]
  exact ⟨rfl,rfl⟩

theorem owner_words (pc : s.pc = 0x13c0) (base : s.getReg .x2 = 0x18d0)
    (run : Steps image s 310 424 t) (args : Arguments s a p)
    (digest : s.getMem 4160 = a.extractLsb' 0 64) :
    t.getMem 4376 = word (OwnerPath.height (owner (profile p))) ∧
      t.getMem 4368 = word (ownerRow a (profile p)) := by
  let u := Stores.pay.res.toState (Stores.save.res.toState s)
  have col : u.getReg .x16 = word p.2.1.val := args.column
  have rowEq : u.getReg .x12 = word p.2.2.2.val := args.row
  have raw : u.getMem 4160 = s.getMem 4160 := by
    simp only [u, Result.toState_getMem, Result.toState_getReg, Stores.save.res, Stores.pay.res,
      memEval, Addr.eval, E.eval, RegFile.get, BinOp.eval, base]
    rfl
  rw [Stores.attached_eq pc base run]
  obtain ⟨ht,ix⟩ := decoder_view u base
  rw [col, rowEq, word, word, Fields.depth _ _ (by omega) (by omega)] at ht ix
  rw [raw, digest] at ix
  refine ⟨ht.trans (congrArg word (owner_height p)), ix.trans ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [Fields.headerNat, owner_height, word, BitVec.toNat_ofNat]
  have small : 2^OwnerPath.height (owner (profile p)) ≤ 2^64 := by
    cases owner (profile p) <;> decide
  exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (owner_bound a (profile p)) small)).symm

theorem top_cursor (out : HT3.Output p.2.2.2.val s t) :
    t.getMem 0x1908 = dst (start (profile p) .ht2) := by
  rw [out.path,top_count]
  rfl

theorem lower_cursor (out : Lower.Output l (row p l) (start (profile p) l) ps s t) :
    t.getMem 0x1908 = dst (byLayer l (start (profile p) .ht1)
      (start (profile p) .ht0) (ownerStart (profile p))) := by
  rw [out.path,lower_count]
  cases l <;> rfl

theorem cursor_iff (out : OwnerPath.Output h r (ownerStart k) ps s t) :
    t.getReg .x22 = 0x70d80 ↔ h = owner k := by
  rw [out.matches (owner_room k)]
  cases h <;> clear out <;> revert k <;> decide

theorem final_cursor (out : OwnerPath.Output (owner k) r (ownerStart k) ps s t) :
    t.getReg .x22 = 0x70d80 ∧ t.getMem 0x1908 = 0x70d80 := by
  rw [out.cursor,out.path,total]
  exact ⟨rfl,rfl⟩

end Alias29.U2752.Signer.Scan.PathWire
