import SignRouteTipSaved
import SignLogTransport2752

/-! Insert a first lower tip value on the log image. With both
pointers equal the twin test is one instruction. The END update
and the taken lazy branch add exactly three more. -/
namespace Alias29.U2752.SignerLog.Insert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched codeBase Vacant SavedAt high)
open TopSeek (loc)
open TopHash (stored)
open LowerFrames (seekPC)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {l : Layer} {s t : MachineState} {p dst : Word} {a : BitVec 256}

theorem store (out : Vacant l p dst a t) :
    Steps image t 18 33 (stored t (codeBase l)) := by
  have block : CodeAt image (codeBase l + 236) ((TopHash.code.drop 59).take 18) := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have pc : t.pc = codeBase l + 236 := out.parsed.pc.trans (by cases l <;> rfl)
  have run := symRun_reloc TopHash.store rfl block t pc out.space.valid
  rw [bv_reloc_off _ _ _ 308 (by simp [TopHash.store.res,E.eval])] at run
  exact run

private def endPC (l : Layer) := loc (seekPC l) (matched l + 54)
private def endCode (l : Layer) := ((OwnerMatched.code (matched l)).drop 54).take 3

private def save (l : Layer) : Result :=
  { TopTwins.save.res with
    pc := .ite .eq (.reg .x7) (.c 0)
      (.c (loc (seekPC l) 18)) (.c (loc (seekPC l) (matched l + 57))) }

private theorem save_exec (l : Layer) :
    symRun {} (endCode l) (endPC l) 3 = some (save l) := by
  cases l <;> rfl

private theorem finish (pc : s.pc = endPC l) (mode : s.getReg .x7 = 0)
    (frame : TopTwins.Frame s) :
    Steps image s 3 3 (TopTwins.save.res.st.toState s (loc (seekPC l) 18)) := by
  have block : CodeAt image (endPC l) (endCode l) := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have run := symRun_sound (save_exec l) block s pc frame.validSave
  have here : (save l).pc.eval s = loc (seekPC l) 18 := by
    change (if s.getReg .x7 == 0 then loc (seekPC l) 18 else _) = _
    rw [mode,if_pos (by decide)]
  rw [Result.toState,here] at run
  exact run

theorem empty (pc : s.pc = loc (seekPC l) (matched l + 43))
    (mode : s.getReg .x7 = 0) (eq : s.getReg .x16 = s.getReg .x8)
    (frame : TopTwins.Frame s) :
    ∃ z, Steps image s 4 4 z ∧ z.pc = loc (seekPC l) 18 ∧
      RegsPreserved [.x16] s z ∧ z.getReg .x16 = s.getReg .x8 + 32 ∧
      ∀ x, z.getMem x = if x = s.getReg .x4 then TopTwins.endWord s else s.getMem x := by
  have block : TopTwins.ScanAt image (loc (seekPC l) (matched l + 43)) := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have run := TopTwins.testSteps_shared block pc
  rw [if_pos eq,show loc (seekPC l) (matched l + 43) + 44 = endPC l by cases l <;> rfl] at run
  let v := TopTwins.test.res.st.toState s (endPC l)
  have last := finish (s := v) (l := l) rfl mode ⟨frame.aligned,frame.room⟩
  refine ⟨_,run.trans last,rfl,?_,rfl,?_⟩
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | rfl
  · intro x
    exact TopTwins.save_mem v x _

/-- No earlier equal entry can be flagged. Store the reduced value
and both zero link words, advance the cursor, and return to seek. -/
theorem first (out : Vacant l p dst a t) :
    ∃ z, Steps image t 22 37 z ∧ SavedAt l p dst a t z := by
  have below : p.toNat < dst.toNat := by
    have bound := out.space.nodeBefore
    rw [out.ptr,out.dest] at bound
    omega
  have upper : dst.toNat + 32 ≤ MEMORY_BYTES := out.dest ▸ out.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  obtain ⟨_,pc,kept,ptr,init,ready⟩ := out.store
  let v := stored t (codeBase l)
  have node : v.getReg .x4 = p := (kept _ (by decide)).trans out.ptr
  have mode : v.getReg .x7 = 0 := (kept _ (by decide)).trans out.batch
  obtain ⟨z,run,done,regs,cur,write⟩ := empty pc mode (init.trans ptr.symm) ready.frame
  have reg : RegsPreserved [.x8,.x9,.x16,.x19] t z :=
    kept.trans regs (fun _ h => h) (by decide)
  have outside (x : Word)
      (gap : x.toNat < dst.toNat ∨ dst.toNat + 32 ≤ x.toNat) :
      v.getMem x = t.getMem x := by
    have outside (d : Word) (hd : d.toNat < 32) : x ≠ dst + d := by
      intro e
      rw [e,BitVec.toNat_add_of_lt (by omega)] at gap
      omega
    rw [show v = stored t (codeBase l) from rfl,out.store_mem x,if_neg (outside _ (by decide)),if_neg (outside _ (by decide)),
      if_neg (outside _ (by decide)),if_neg (by rintro rfl; omega)]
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
  refine ⟨z,(store out).trans run,done,reg,(regs _ (by decide)).trans ptr,?_,?_,?_,?_,?_,?_,?_,?_⟩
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

#print axioms first
#print axioms store
#print axioms empty
end Alias29.U2752.SignerLog.Insert
