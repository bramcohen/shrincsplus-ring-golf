import SignLowerStartup
import SignLogTransport2752

/-! The three lower tree calls on the failure-log image. Count the five
ordinary instructions before the leaf builder and the ten after its return
separately. HT0 loads a larger offer count in the latter block. -/

namespace Alias29.U2752.SignerLog.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer callPC resultPC treePC)
open LowerFrames (choose enter resumePC low)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

variable {l : Layer} {s t : MachineState}

private theorem single {c : Nat} (eq : fetch image s = fetch Signer.image s)
    (run : Steps Signer.image s 1 c t) : Steps image s 1 c t := by
  cases run with
  | step op step rest =>
    cases rest
    exact .step (eq.trans op) step (.refl _)

private theorem call (hp : s.pc = callPC l) :
    Steps image s 1 1 ((s.setReg .x1 (resultPC l)).setPC (treePC l)) := by
  have here : fetch image s = fetch Signer.image s :=
    fetch_eq s (fun _ => by rw [hp]; cases l <;> unfold Clear <;> decide)
  exact single here (Signer.Scan.Attached.call hp)

private def window (pc : Word) (n : Nat) :=
  (image.code.drop (idx pc)).take n

private theorem prologue (l : Layer) :
    CodeAt image (treePC l) (window (treePC l) 4) ∧
      symRun {} (window (treePC l) 4) (treePC l) 4 = some (enter l) := by
  cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl, rfl⟩

/-- Entry after the caller's JAL, as in a lower tree request. -/
theorem entry (hp : s.pc = treePC l) :
    ∃ t, Steps image s 4 4 t ∧ LowerFrames.Leaf l (s.getReg .x1) s t := by
  obtain ⟨code,run⟩ := prologue l
  have mem (a : Word) : ((enter l).toState s).getMem a =
      if a = 0xb2008 then s.getReg .x11 else if a = 0xb2000 then s.getReg .x1 else s.getMem a := rfl
  refine ⟨_,symRun_sound run code s hp True.intro,rfl,rfl,rfl,?_,?_,?_,
    SymState.regsPreserved (st := (enter l).st) rfl s _⟩
  · rw [mem,if_neg (by decide),if_pos rfl]
  · rw [mem,if_pos rfl]
  · intro a h1 h2
    rw [mem,if_neg h2,if_neg h1]

/-- Save the caller link and tree index, then jump to the appropriate builder.
The only register changes on the way in are x1 and x3. -/
theorem to_leaves (hp : s.pc = callPC l) :
    ∃ t, Steps image s 5 5 t ∧ LowerFrames.Leaf l (resultPC l) s t := by
  let v := (s.setReg .x1 (resultPC l)).setPC (treePC l)
  obtain ⟨t,steps,out⟩ := entry (l := l) (s := v) rfl
  refine ⟨t,(call hp).trans steps,out.pc,out.ret,out.control,out.saved,out.index,out.mem,?_⟩
  intro r hr
  rw [out.kept r hr]
  cases r <;> first | rfl | exact absurd hr (by decide)

def offers (l : Layer) : Word := choose l 1100000 1090041 1328199

private def port0 := window (resumePC .ht0) 10
shrincs_block setup0 := symRun {} port0 (resumePC .ht0) 10

private def setup (l : Layer) : Result :=
  choose l setup0.res (LowerFrames.ports .ht1) (LowerFrames.ports .ht2)

private theorem setup_code (l : Layer) :
    CodeAt image (resumePC l) (window (resumePC l) 10) ∧
      symRun {} (window (resumePC l) 10) (resumePC l) 10 = some (setup l) := by
  cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl, rfl⟩

structure Ports (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = LowerFrames.start l
  control : t.getReg .x3 = 0xb2000
  mode : t.getReg .x5 = 0
  packet : t.getReg .x10 = 0x2000
  size : t.getReg .x11 = 64
  output : t.getReg .x12 = 0x2040
  index : t.getMem 0x2008 = s.getMem 0xb2008
  count : t.getMem 0xb2010 = low (s.getMem 0xb2010) (offers l)
  mem : ∀ a, a ≠ 0x2008 → a ≠ 0xb2010 → t.getMem a = s.getMem a
  kept : RegsPreserved [.x3,.x5,.x8,.x10,.x11,.x12] s t

theorem ports (hp : s.pc = resumePC l) : ∃ t, Steps image s 10 10 t ∧ Ports l s t := by
  obtain ⟨code,run⟩ := setup_code l
  have ok : (setup l).obligs s := by cases l <;> trivial
  have steps : Steps image s 10 10 ((setup l).toState s) := by
    have h := symRun_sound run code s hp ok
    cases l <;> exact h
  have mem (a : Word) : ((setup l).toState s).getMem a =
      if a = 0x2008 then s.getMem 0xb2008 else if a = 0xb2010 then
        low (s.getMem 0xb2010) (offers l) else s.getMem a := by cases l <;> rfl
  refine ⟨_,steps,by cases l <;> rfl,by cases l <;> rfl,by cases l <;> rfl,by cases l <;> rfl,
    by cases l <;> rfl,by cases l <;> rfl,?_,?_,?_,
    SymState.regsPreserved (st := (setup l).st) (by cases l <;> rfl) s _⟩
  · rw [mem,if_pos rfl]
  · rw [mem,if_neg (by decide),if_pos rfl]
  · intro a h1 h2
    rw [mem,if_neg h1,if_neg h2]

theorem Ports.original (p : Ports l s t) (same : l ≠ .ht0) : LowerFrames.Ports l s t := by
  refine ⟨p.pc,p.control,p.mode,p.packet,p.size,p.output,p.index,?_,p.mem,p.kept⟩
  rw [p.count]
  cases l <;> first | rfl | contradiction

#print axioms entry
#print axioms to_leaves
#print axioms ports
#print axioms Ports.original
end Alias29.U2752.SignerLog.TreeCall
