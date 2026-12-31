import SignHistoryBitmapUpdate
import SignLogAppend2752
import SignLogRefusalRetry2752

/-! The local write in FSOwnerImage2752 §3. Each handler records its
failed stage in the bitmap/log representation and joins retry. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Refusal (Row)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

variable {s t : MachineState} {fs : History Place} {p : Place} {f : Stage}

structure Both (fs : History Place) (s : MachineState) : Prop where
  bitmap : Bitmap.inv fs (Bitmap.mem s)
  log : Keys.LogInv fs s

/-- Agreement on the two tables and the 27 log words suffices. -/
theorem Both.frame (ok : Both fs s)
    (keep : ∀ q, Refusal.Region q → t.getMem q = s.getMem q) : Both fs t := by
  refine ⟨Bitmap.preserve ok.bitmap ?_, ok.log.frame (fun i hi => keep _ (.inr (.inr ⟨i,hi,rfl⟩)))⟩
  intro q h
  apply keep
  exact h.elim Or.inl (fun h => .inr (.inl h))

/-- Data that must still be present when a failed tree returns. -/
def SavedFor (s : MachineState) (p : Place) : Stage → Prop
  | .third => s.getMem 0x1910 = Bitmap.addr3 p
  | .second => s.getMem 0x1918 = Bitmap.addr2 p ∧ s.getMem 0x1920 = Bitmap.mask p
  | .first | .owner => (s.getMem 4320).toNat = Keys.pos p

def failurePC : Stage → Word
  | .third => 0x142c
  | .second => 0x143c
  | .first => 0x8cd8
  | .owner => 0x8ce8

def FailureAt' (s : MachineState) (p : Place) (f : Stage) : Prop :=
  s.pc = failurePC f ∧ SavedFor s p f

def failedStage : Row → Stage
  | .ht0 => .first
  | .ht1 => .second
  | .ht2 => .third
  | .owner4 | .owner5 | .owner6 => .owner

private theorem room_keys (room : fs.length < 26) : (Keys.keys fs).length < 26 :=
  lt_of_le_of_lt (List.length_filterMap_le Keys.entryKey fs.reverse)
    (by rw [List.length_reverse]; exact room)

private theorem ready (r : Row) (saved : SavedFor s p (failedStage r))
    (ok : Both fs s) (room : fs.length < 26) : r.Ready s := by
  have h : SignerLog.Log.count s < 26 := by rw [ok.log.count]; exact room_keys room
  cases r with
  | ht0 | owner4 | owner5 | owner6 => exact h
  | ht1 =>
    simp only [Row.Ready, show s.getMem 0x1918 = Bitmap.addr2 p from saved.1]
    exact Bitmap.addr2_bounds p
  | ht2 =>
    simp only [Row.Ready, show s.getMem 0x1910 = Bitmap.addr3 p from saved]
    exact Bitmap.addr3_bounds p

private theorem append_bitmap {key : Word} (app : SignerLog.Log.Appended s t key)
    (small : SignerLog.Log.count s < 26) (q : Word) (area : Bitmap.Region q) :
    t.getMem q = s.getMem q := by
  apply app.old
  · rintro rfl
    exact absurd area (by unfold Bitmap.Region; decide)
  · rintro rfl
    unfold Bitmap.Region at area
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at area
    omega

private theorem log_same (ok : Both fs s) (keep : Refusal.LogFrame s t)
    (eq : Keys.keys ((p,f) :: fs) = Keys.keys fs) : Keys.LogInv ((p,f) :: fs) t := by
  apply Keys.Holds.inv
  rw [eq]
  exact (ok.log.frame keep).holds

/-- The byte writes leave every log slot intact. The two append routines
leave every bitmap word intact. Each case represents one more failed visit. -/
theorem Both.record (ok : Both fs s) (room : fs.length < 26)
    (r : Row) (saved : SavedFor s p (failedStage r)) (effect : r.Effect s t) :
    Both ((p,failedStage r) :: fs) t := by
  have space := room_keys room
  have small : SignerLog.Log.count s < 26 := by rw [ok.log.count]; exact space
  cases r with
  | ht2 =>
    simp only [Row.Effect] at effect
    have mem := effect.1.mem
    rw [show s.getMem 0x1910 = Bitmap.addr3 p from saved] at mem
    refine ⟨Bitmap.preserve (Bitmap.update ok.bitmap p .third) (fun a _ => congrFun mem a),
      log_same ok effect.2 ?_⟩
    simp [failedStage, Keys.keys, Keys.entryKey, List.filterMap_append]
  | ht1 =>
    simp only [Row.Effect] at effect
    have mem := effect.1.mem
    rw [Refusal.merged, show s.getMem 0x1918 = Bitmap.addr2 p from saved.1,
      show s.getMem 0x1920 = Bitmap.mask p from saved.2] at mem
    refine ⟨Bitmap.preserve (Bitmap.update ok.bitmap p .second) (fun a _ => congrFun mem a),
      log_same ok effect.2 ?_⟩
    simp [failedStage, Keys.keys, Keys.entryKey, List.filterMap_append]
  | ht0 =>
    simp only [Row.Effect] at effect
    refine ⟨Bitmap.preserve (Bitmap.update ok.bitmap p .first) (append_bitmap effect small), ?_⟩
    rw [Keys.branch_point _ p saved] at effect
    have inv := Keys.inv_append ok.log space (by have := Keys.pos_lt p; unfold Keys.branch; omega) effect
    rw [← Keys.keys_first] at inv
    exact inv.inv
  | owner4 | owner5 | owner6 =>
    simp only [Row.Effect] at effect
    refine ⟨Bitmap.preserve (Bitmap.update ok.bitmap p .owner) (append_bitmap effect small), ?_⟩
    rw [Keys.leaf_point _ p saved] at effect
    have inv := Keys.inv_append ok.log space (by have := Keys.pos_lt p; unfold Keys.leaf; omega) effect
    rw [← Keys.keys_owner] at inv
    exact inv.inv

/-- The §3 write starts at the failure handler, independent of how it was reached. -/
theorem write (site : FailureAt' s p f) (base : s.getReg .x2 = 0x18d0)
    (ok : Both fs s) (room : fs.length < 26) :
    ∃ j, j ≤ 13 ∧ ∃ t, Steps image s j j t ∧ t.pc = 0x1450 ∧
      t.getReg .x2 = 0x18d0 ∧ Both ((p,f) :: fs) t ∧
      ∀ q, ¬ Refusal.Region q → t.getMem q = s.getMem q := by
  have row : ∃ r, failedStage r = f := by
    cases f with
    | third => exact ⟨.ht2,rfl⟩
    | second => exact ⟨.ht1,rfl⟩
    | first => exact ⟨.ht0,rfl⟩
    | owner => exact ⟨.owner4,rfl⟩
  obtain ⟨r,rfl⟩ := row
  have pc : s.pc = r.failure := site.1.trans (by cases r <;> rfl)
  have pre := ready r site.2 ok room
  obtain ⟨t,steps,done,sp,_,effect⟩ := r.handle pc base pre
  exact ⟨r.extra,r.extra_le,t,steps,done,sp,ok.record room r site.2 effect,r.frame pre effect⟩

/-- Specialization to all six status-four cuts, with no history assumption
at the intermediate state where the caller dispatches to its handler. -/
theorem write_refusal (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4)
    (base : s.getReg .x3 = r.control) (link : s.getMem r.control = r.caller)
    (stack : s.getReg .x2 = 0x18d0) (saved : SavedFor s p (failedStage r))
    (ok : Both fs s) (room : fs.length < 26) :
    ∃ u, Steps image s (9 + r.extra) (9 + r.extra) u ∧ u.pc = 0x1450 ∧
      u.getReg .x2 = 0x18d0 ∧ u.getReg .x10 = 0 ∧ u.getMem 4320 = s.getMem 4320 ∧
      Both ((p,failedStage r) :: fs) u ∧ ∀ q, ¬ Refusal.Region q → u.getMem q = s.getMem q := by
  obtain ⟨t,u,_,miss,_,steps,done,sp,zero,packed,effect,frame⟩ :=
    r.retry pc four base link stack (ready r saved ok room)
  have mem (q : Word) : t.getMem q = s.getMem q := congrFun miss.mem q
  have keep : Both fs t := ok.frame (fun q _ => mem q)
  have point : SavedFor t p (failedStage r) := by
    cases r <;> simp only [failedStage, SavedFor, mem] <;> exact saved
  exact ⟨u,steps,done,sp,zero,packed,keep.record room r point effect,frame⟩

#print axioms Both.frame
#print axioms Both.record
#print axioms write
#print axioms write_refusal
end Alias29.U2752.SignerLog.Scan
