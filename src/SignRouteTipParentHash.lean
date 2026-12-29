import SignRouteTipAtPair
import OwnerMatched2752

/-! The first matched parent in each lower tree. With no old records
there is exactly one twin test and no record to mark. -/
namespace Alias29.U2752.OwnerMatched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open TopTwins (charge endWord)
open TopHash HT3.Matched
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {b : Word} {i m : Nat} {s : MachineState}

private theorem empty_scan (site : Site b i) (pc : s.pc = loc b (i+43))
    (h : TopTwins.Layout s 0) (mode : s.getReg .x7 = 0) :
    ∃ t, Steps Signer.image s 4 4 t ∧ Scanned b i s t 0 := by
  have eq : s.getReg .x16 = s.getReg .x8 := BitVec.eq_of_toNat_eq (by simpa using h.entries)
  have test := TopTwins.testSteps_shared site.twins pc
  rw [if_pos eq,show loc b (i+43)+44 = loc b (i+54) from shift 11] at test
  let u := TopTwins.test.res.st.toState s (loc b (i+54))
  have frame : TopTwins.Frame u := ⟨h.frame.aligned,h.frame.room⟩
  obtain ⟨t,steps,w⟩ := finish site (s := u) rfl frame
  rw [show u.getReg .x7 = 0 from mode] at steps
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [w.mem,if_pos (show s.getReg .x4 = u.getReg .x4 from rfl)]
    rfl
  have regs : RegsPreserved [.x16,.x19,.x26] s u := SymState.regsPreserved rfl s _
  refine ⟨t,test.trans steps,w.pc,regs.trans w.regs (fun _ h => h) (by decide),
    w.cursor,?_,?_,s,.inl ⟨fun _ h => by omega,rfl,fun _ => rfl⟩,w.regs _ (by decide),?_⟩
  · rw [word,endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := h.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [word,endWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro q hq
    rw [w.mem,if_neg (show q ≠ u.getReg .x4 from hq)]
    rfl

/-- Exact cost of a non-batch match when the destination list is empty. -/
theorem empty_exact (q : Hash) (site : Site b i) (pc : s.pc = loc b i)
    (pair : PairReady s) (table : Table s 0 m) (mode : s.getReg .x7 = 0) :
    ∃ t, LowerLeaf.Exact q s t 47 194 1 ∧ OwnerMatched.Inserted b i s t (q (request s)) 0 m := by
  have call := pair.call_shared site.pair (pc.trans at_entry.symm)
  have ask : LowerLeaf.Exact q (pairState s (origin b i))
      (writeHash (pairState s (origin b i)) (q (request s))) 1 130 1 := by
    unfold request
    rw [← call.input]
    exact .hash call.op call.ports.mode call.valid (by rw [call.input]; rfl)
  obtain ⟨u,path,next,f,r⟩ := reply site pc pair table (q (request s))
  obtain ⟨t,scan,scanned⟩ := empty_scan site next f.layout (f.mode.trans mode)
  exact ⟨t,LowerLeaf.Exact.trans (.steps call.prep) (ask.trans (.steps (path.trans scan))),
    OwnerMatched.insert table f r scanned⟩

#print axioms empty_exact
end Alias29.U2752.OwnerMatched

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut lists seekPC)
open TopSeek (word first field loc)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m w f : MachineState} {h : Hash}

def parentHeader (l : Layer) : Word := LowerFrames.choose l 0x200 0x1200 0x2200

theorem PairEntry.header (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    TopHash.header m = parentHeader l := by
  have init := d.init.ready.read (cut l / 2) (by cases l <;> decide) (by cases l <;> decide)
  have pos : LowerFrames.position l (cut l / 2) = (LowerFrames.w (cut l / 2),0) := by
    cases l <;> decide +kernel
  rw [TopHash.header,a.ordered.frame,a.heap d _ (by cases l <;> decide) (by cases l <;> decide)
    (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide),
    parentPtr,init.header,LowerFrames.origin,LowerFrames.level,pos]
  cases l <;> rfl

def parentWords (l : Layer) (h : Hash) (u : MachineState) (index : Word) : Nat → Word
  | 0 => parentHeader l
  | 1 => index
  | 2 => (firstAnswer l h u).extractLsb' 0 64
  | 3 => high l (firstAnswer l h u)
  | 4 => (secondAnswer l h u).extractLsb' 0 64
  | 5 => high l (secondAnswer l h u)
  | _ => 0

theorem PairEntry.words (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    TopHash.pairWords m = parentWords l h u (r.getReg .x11) := by
  obtain ⟨⟨ll,lh,_⟩,rl,rh,_⟩ := a.records d
  funext j
  match j with
  | 0 => exact a.header d
  | 1 => exact a.index d
  | 2 => rw [TopHash.pairWords,a.ordered.left]; exact ll
  | 3 => rw [TopHash.pairWords,a.ordered.left]; exact lh
  | 4 => rw [TopHash.pairWords,a.ordered.right]; exact rl
  | 5 => rw [TopHash.pairWords,a.ordered.right]; exact rh
  | _+6 => rfl

def parentAnswer (l : Layer) (h : Hash) (u : MachineState) (index : Word) :=
  h (TopHash.packet (parentWords l h u index))

abbrev ParentStored (h : Hash) (l : Layer) (r u m w : MachineState) :=
  OwnerMatched.Inserted (seekPC l) (matched l) m w (parentAnswer l h u (r.getReg .x11))
    0 (parentMod l)

theorem PairEntry.parent (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    ∃ w, LowerLeaf.Exact h m w 47 194 1 ∧ ParentStored h l r u m w := by
  obtain ⟨w,path,out⟩ := OwnerMatched.empty_exact h (site l) a.pc (a.ready d) (a.table d)
    a.ordered.mode
  rw [OwnerMatched.request,a.words d] at out
  exact ⟨w,path,out⟩

#print axioms PairEntry.header
#print axioms PairEntry.words
#print axioms PairEntry.parent
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
