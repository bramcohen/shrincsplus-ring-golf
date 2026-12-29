import SignRouteTipReduce
import SignLogTransport2752
import Uniform2752TracePrefix

/-! End of a lower tip on the log signer. HT0 parses the first reply.
HT1 and HT2 send one more packet. Check the two instruction windows
on both images, then reuse the installed parser's register and memory
postconditions by determinism. -/
namespace Alias29.U2752.SignerLog.TipReply
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip
open LowerFrames (tipPC choose)
open Issued (QueryAt)
open SignLoop.Counter (TPrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t u : MachineState} {a : BitVec 256} {h : Hash}

private theorem second_at (more : l ≠ .ht0) : CodeAt image (tipPC l + 124) secondCode := by
  cases l
  · exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  · exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  · exact (more rfl).elim

private theorem pack_exec (l : Layer) :
    symRun {noAlias := true} secondCode (tipPC l + 124) 16 = some (pack l) := by
  cases l <;> rfl

theorem extra_call (more : l ≠ .ht0) (pc : s.pc = tipPC l + 124) (ans : Answer s a) :
    Steps image s 15 15 (packet l s) ∧
    QueryAt image (query (s.getReg .x9) (s.getMem 0x2008) a) (packet l s) := by
  have ok : (pack l).obligs s := by
    simp only [Result.obligs,pack,extra.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ans.src,ans.dst]
    decide
  have old := (second more pc ans).2
  exact ⟨symRun_sound (pack_exec l) (second_at more) s pc ok,
    symRun_ecall (pack_exec l) (second_at more) s ok rfl,old.mode,old.valid,old.input⟩

private theorem same_end {im : Image} {k c d : ℕ} (r : Steps im s k c t) (q : Steps im s k d u) :
    t = u := by
  induction r generalizing u d with
  | refl => cases q; rfl
  | step f g _ ih =>
    cases q with
    | step fetch step tail =>
      rw [f] at fetch
      cases fetch
      rw [g] at step
      cases step
      exact ih tail

private theorem tail_exec (l : Layer) :
    symRun {} (tailCode l) (finalPC l) 3 = some (tail l) := by
  cases l <;> rfl

private theorem instructions {im : Image} (start : CodeAt im (finalPC l) (tailCode l))
    (body : CodeAt im (reducePC l) reduceCode) (pc : s.pc = finalPC l) (ans : Answer s a) :
    Steps im s 13 16 (endState l ((tail l).toState s)) := by
  let v := (tail l).toState s
  have jump : Steps im s 3 3 v := by
    have step := symRun_sound (tail_exec l) start s pc (by cases l <;> trivial)
    cases l <;> exact step
  have dst : v.getReg .x12 = 0x2040 := by cases l <;> exact ans.dst
  have ok : reduce.res.obligs v := by
    simp only [Result.obligs,reduce.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst]
    decide
  have step := symRun_reloc reduce rfl body v rfl ok
  have eq : reduce.res.pc.eval v + (reducePC l - 0x1000#64) = reducePC l + 40 := by
    cases l <;> rfl
  rw [eq] at step
  exact jump.trans step

theorem parsed (pc : s.pc = finalPC l) (ans : Answer s a) :
    ∃ t, Steps image s 13 16 t ∧ Parsed l t a ∧ Frame s t := by
  obtain ⟨t,run,res,f⟩ := Signer.Scan.Attached.Route.LowerCall.Tip.parse pc ans
  have both (im : Image) (same : im = Signer.image ∨ im = image) :
      Steps im s 13 16 (endState l ((tail l).toState s)) := by
    apply instructions _ _ pc ans
    all_goals rcases same with rfl | rfl <;> cases l <;>
      exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have eq := same_end run (both _ (.inl rfl))
  exact ⟨t,eq.symm ▸ both _ (.inr rfl),res,f⟩

/-- Only the middle layers send the extra packet. -/
def queries (l : Layer) (s : MachineState) (a : BitVec 256) : List Query :=
  match l with
  | .ht0 => []
  | _ => [query (s.getReg .x9) (s.getMem 0x2008) a]

def ordinary (l : Layer) : ℕ := choose l 16 31 31

theorem charges (l : Layer) (s : MachineState) (a : BitVec 256) :
    (queries l s a).length = blocks l - 1 ∧
    ordinary l + 130 * (queries l s a).length = replyCycles l := by
  cases l <;> exact ⟨rfl,rfl⟩

/-- Keep the split around the optional HASH for composing exact
instruction counts and the ordered trace with a continuation. -/
def Path (l : Layer) (h : Hash) (s : MachineState) (a : BitVec 256) (t : MachineState) : Prop :=
  match l with
  | .ht0 => Steps image s 13 16 t
  | _ =>
    let q := query (s.getReg .x9) (s.getMem 0x2008) a
    Steps image s 15 15 (packet l s) ∧ QueryAt image q (packet l s) ∧
      Steps image (writeHash (packet l s) (h q)) 13 16 t

theorem finish (h : Hash) (pc : s.pc = tipPC l + 124) (ans : Answer s a) :
    ∃ t, Path l h s a t ∧ Parsed l t (reply l h (s.getReg .x9) (s.getMem 0x2008) a) ∧
      Frame s t := by
  rcases Classical.em (l = .ht0) with rfl|more
  · obtain ⟨t,steps,out,frame⟩ := parsed (l := .ht0) pc ans
    exact ⟨t,steps,out,frame⟩
  obtain ⟨steps,op⟩ := extra_call more pc ans
  let b := h (query (s.getReg .x9) (s.getMem 0x2008) a)
  obtain ⟨answer,frame⟩ := second_reply l ans b
  have pos : (writeHash (packet l s) b).pc = finalPC l := by
    cases l <;> first | rfl | exact (more rfl).elim
  obtain ⟨t,done,out,w⟩ := parsed pos answer
  refine ⟨t,?_,?_,frame.trans w⟩
  · cases l <;> first | exact ⟨steps,op,done⟩ | exact (more rfl).elim
  · cases l <;> first | exact out | exact (more rfl).elim

theorem Path.prefix (p : Path l h s a t) :
    TPrefix image h (Eq t) s (queries l s a) (blocks l - 1) (ordinary l) := by
  cases l
  · simp [Path] at p
    exact .steps p.1 (.hash p.2.1 (.steps p.2.2 (.next rfl)))
  · simp [Path] at p
    exact .steps p.1 (.hash p.2.1 (.steps p.2.2 (.next rfl)))
  · simp [Path] at p
    exact .steps p (.next rfl)

#print axioms extra_call
#print axioms parsed
#print axioms charges
#print axioms finish
#print axioms Path.prefix
end Alias29.U2752.SignerLog.TipReply
