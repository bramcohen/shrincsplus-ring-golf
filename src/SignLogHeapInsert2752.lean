import SignRouteTipSaved
import SignLogCapLowerFields2752
import SignLogCapLowerDeepSave2752

/-! Insert a first lower tip value on the capped log image. Below
depth one the append call reloads START and returns. Equal pointers
leave one twin test, the END update and the taken lazy branch. -/
namespace Alias29.U2752.SignerLog.Insert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Initial)
open Signer.Scan.Attached.Route.LowerCall.Tip
  (matched codeBase site Vacant SavedAt Landed firstAnswer headSlot)
open TopSeek (loc)
open OwnerMatched.Meter (pending resumed)
open LowerFrames (seekPC addr cut)
open LogHeads (appendPC)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {l : Layer} {s t : MachineState} {p dst : Word} {a : BitVec 256}

theorem store (out : Vacant l p dst a t) (deep : TopHash.parent t ≠ t.getReg .x6) :
    Steps image t 22 37 (resumed l (pending l t)) := by
  have pc : t.pc = codeBase l + 236 := out.parsed.pc.trans (by cases l <;> rfl)
  have next : LogHeads.Append.parent (pending l t) ≠ (pending l t).getReg .x6 := by
    rw [(OwnerMatched.Meter.node l out.space).2]
    exact deep
  have call := OwnerMatched.Meter.deeper (s := pending l t) (l := l) rfl out.space.nodeFrame next
  exact (OwnerMatched.Meter.write pc out.space).trans call

theorem empty (pc : s.pc = loc (seekPC l) (matched l + 43))
    (mode : s.getReg .x7 = 0) (eq : s.getReg .x16 = s.getReg .x8)
    (frame : TopTwins.Frame s) :
    ∃ z, Steps image s 4 4 z ∧ z.pc = loc (seekPC l) 18 ∧
      RegsPreserved [.x16] s z ∧ z.getReg .x16 = s.getReg .x8 + 32 ∧
      ∀ x, z.getMem x = if x = s.getReg .x4 then TopTwins.endWord s else s.getMem x := by
  have run := TopTwins.testSteps_shared (OwnerMatched.Meter.twins l) pc
  rw [if_pos eq,show loc (seekPC l) (matched l + 43) + 44 =
    loc (seekPC l) (matched l + 54) from OwnerMatched.shift 11] at run
  let v := TopTwins.test.res.st.toState s (loc (seekPC l) (matched l + 54))
  have zero : v.getReg .x7 = 0 := mode
  obtain ⟨z,last,w⟩ := OwnerMatched.Meter.finish (site l) (OwnerMatched.Meter.exit_at l)
    zero rfl ⟨frame.aligned,frame.room⟩
  rw [zero,show TopTwins.charge 0 = 3 from rfl] at last
  refine ⟨z,run.trans last,?_,?_,?_,w.mem⟩
  · rw [w.pc,OwnerMatched.destination,if_pos zero]
  · intro r hr
    rw [w.regs r hr]
    cases r <;> rfl
  · rw [w.cursor,if_pos zero]
    rfl

/-- No earlier equal entry can be flagged. The helper leaves its
return address in x1. All other saved-state guarantees are unchanged. -/
theorem first (out : Vacant l p dst a t) (deep : TopHash.parent t ≠ t.getReg .x6) :
    ∃ z, Steps image t 26 41 z ∧ SavedAt l p dst a (t.setReg .x1 (appendPC l + 4)) z := by
  have below : p.toNat < dst.toNat := by
    have bound := out.space.nodeBefore
    rw [out.ptr,out.dest] at bound
    omega
  have upper : dst.toNat + 32 ≤ MEMORY_BYTES := out.dest ▸ out.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  let v := resumed l (pending l t)
  have pc : v.pc = loc (seekPC l) (matched l + 43) := by cases l <;> rfl
  have kept : RegsPreserved [.x8,.x9,.x16,.x19] (t.setReg .x1 (appendPC l + 4)) v := by
    intro r hr
    cases r <;> first | exact absurd hr (by decide) | rfl
  have node : v.getReg .x4 = p := out.ptr
  have mode : v.getReg .x7 = 0 := out.batch
  have ptr : v.getReg .x8 = dst := out.dest
  have init : v.getReg .x16 = dst := (OwnerMatched.Meter.node l out.space).1.trans out.start
  have frame : TopTwins.Frame v := by
    have hi := out.space.nodeFrame.hi
    exact ⟨out.space.nodeFrame.align,show (t.getReg .x4).toNat + 8 ≤ MEMORY_BYTES by omega⟩
  obtain ⟨z,run,done,regs,cur,write⟩ := empty pc mode (init.trans ptr.symm) frame
  have reg : RegsPreserved [.x8,.x9,.x16,.x19] (t.setReg .x1 (appendPC l + 4)) z :=
    kept.trans regs (fun _ h => h) (by decide)
  have outside (x : Word)
      (gap : x.toNat < dst.toNat ∨ dst.toNat + 32 ≤ x.toNat) :
      v.getMem x = t.getMem x := by
    exact OwnerMatched.Meter.away l out.space x (by rw [out.dest]; exact gap)
  have record : z.getMem p = replaceWord32 (t.getMem p) 1 ((dst+32).truncate 32) := by
    rw [write,node,if_pos rfl,TopTwins.endWord,node,ptr,outside _ (.inl below)]
  have read (x : Word) (hx : x ≠ p) : z.getMem x = v.getMem x := by
    rw [write,node,if_neg hx]
  have apart (d : Word) (hd : d.toNat < 32) : dst + d ≠ p := by
    intro e
    rw [← e,BitVec.toNat_add_of_lt (by omega)] at below
    omega
  have ne (d e : Word) (h : d ≠ e) : dst + d ≠ dst + e :=
    fun eq => h ((BitVec.add_right_inj _).mp eq)
  have ne0 (d : Word) (h : 0 ≠ d) : dst ≠ dst + d := by
    simpa using ne 0 d h
  have mem (x : Word) (hx : x ≠ p) :=
    (read x hx).trans (out.store_mem x)
  refine ⟨z,(store out deep).trans run,done,reg,(regs _ (by decide)).trans ptr,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [cur,ptr]
  · rw [record,(WordMem.extractWord32_replaceWord32_other _ _).2,← out.ptr]
    exact out.start
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have size : (32 : Word).toNat = 32 := rfl
    rw [record,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · rw [mem _ (by simpa using apart 0 (by decide)),if_neg (ne0 _ (by decide)),
      if_neg (ne0 _ (by decide)),if_neg (ne0 _ (by decide)),if_pos rfl]
  · rw [mem _ (apart _ (by decide)),if_neg (ne _ _ (by decide)),
      if_neg (ne _ _ (by decide)),if_pos rfl]
  · rw [mem _ (apart _ (by decide)),if_neg (ne _ _ (by decide)),if_pos rfl]
  · rw [mem _ (apart _ (by decide)),if_pos rfl]
  · intro x hx gap
    exact (read x hx).trans (outside x gap)

/-- The first descent supplies both the vacant slot and the deeper-row test. -/
theorem first_landed {h : Hash} {u r : MachineState} (out : Landed h l u s t)
    (init : Initial l r u s) :
    ∃ z, Steps image t 26 41 z ∧ SavedAt l (addr (cut l)) (headSlot l) (firstAnswer l h u)
      (t.setReg .x1 (appendPC l + 4)) z := by
  have slot := out.firstSlot init
  apply first (out.vacant slot)
  rw [slot.parent,out.root]
  cases l <;> decide

#print axioms first_landed
#print axioms first
#print axioms store
#print axioms empty
end Alias29.U2752.SignerLog.Insert
