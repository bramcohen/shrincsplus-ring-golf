import SignLogShort2752
import SignRouteOfferStep

/-! See docs/reduction/SignLogOfferEnter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t u : MachineState} {h : Hash}

def before (l : Layer) : Walk.Blocks :=
  [((parent l).base,(Stores.UpperOffer.code (parent l)).take 35),
   ((parent l).pc 55,(Stores.UpperOffer.code (parent l)).drop 55),
   ((parent l).callback,packetCode (parent l))]

theorem before_old (l : Layer) : Walk.Placed Signer.image (before l) := by
  cases l <;> refine ⟨?_,?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem before_new (l : Layer) : Walk.Placed image (before l) := by
  cases l <;> refine ⟨?_,?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem test_budget (pc : s.pc = (parent l).base) (ctrl : s.getReg .x3 = 0xb2000) :
    ∃ t, Steps Signer.image s 2 2 t ∧ PathWindow.Quiet image (stop l) s t 2 ∧
      t.pc = (if count s = 0 then (parent l).pc 55 else (parent l).pc 2) ∧
      t.getReg .x3 = 0xb2000 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem := by
  obtain ⟨t,run,pos,_,c,b,_,mem⟩ := Stores.UpperOffer.check pc ctrl
  have ok : Walk.short (before l) 2 s.pc := by rw [pc]; cases l <;> decide +kernel
  exact ⟨t,run,(Walk.shorter l (before_old l) (before_new l) ok run le_rfl).2,pos,c,b,mem⟩

theorem miss (h : Hash) (pc : s.pc = (parent l).pc 55) (ctrl : s.getReg .x3 = 0xb2000)
    (ra : s.getMem 0xb2000 = resultPC l) :
    ∃ t, Prefix image h (stop l) s t 3 ∧ TracePrefix h (stop l) s t 3 [] ∧
      t.pc = resultPC l ∧ t.getReg .x10 = 0 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem := by
  obtain ⟨t,run,pos,flag,sp,_,mem⟩ := Stores.UpperOffer.miss_return pc ctrl (ra.trans (link l).symm)
  have ok : Walk.short (before l) 3 s.pc := by rw [pc]; cases l <;> decide +kernel
  obtain ⟨p,q⟩ := (Walk.shorter l (before_old l) (before_new l) ok run le_rfl).2.sound h
  exact ⟨t,p,q,pos.trans (link l),flag,sp,mem⟩

theorem exhausted (h : Hash) (pc : s.pc = (parent l).base) (ctrl : s.getReg .x3 = 0xb2000)
    (ra : s.getMem 0xb2000 = resultPC l) (none : count s = 0) :
    ∃ t, Prefix image h (stop l) s t 5 ∧ TracePrefix h (stop l) s t 5 [] ∧
      t.pc = resultPC l ∧ t.getReg .x10 = 0 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem := by
  obtain ⟨u,_,quiet,pos,c,b,mem⟩ := test_budget pc ctrl
  obtain ⟨p,q⟩ := quiet.sound h
  obtain ⟨t,r,d,back,flag,sp,keep⟩ := miss h (pos.trans (if_pos none)) c
    (by rw [MachineState.getMem,mem]; exact ra)
  exact ⟨t,p.trans r,q.trans d,back,flag,sp.trans b,keep.trans mem⟩

theorem submit (h : Hash) (pc : s.pc = (parent l).base) (ctrl : s.getReg .x3 = 0xb2000)
    (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ t, Prefix image h (stop l) s t 22 ∧ TracePrefix h (stop l) s t 22 [] ∧ Called (parent l) s t := by
  obtain ⟨u,pre,quiet,pos,_,_,_⟩ := test_budget pc ctrl
  obtain ⟨t,all,called⟩ := Stores.UpperOffer.submit pc ctrl more pair
  obtain ⟨c,run⟩ := Walk.remove (j := 20) pre all rfl
  have ok : Walk.short (before l) 20 u.pc := by rw [pos,if_neg more]; cases l <;> decide +kernel
  obtain ⟨p,q⟩ := quiet.sound h
  obtain ⟨r,d⟩ := (Walk.shorter l (before_old l) (before_new l) ok run le_rfl).2.sound h
  exact ⟨t,p.trans r,q.trans d,called⟩

theorem enter (h : Hash) (pc : s.pc = (parent l).base) (ctrl : s.getReg .x3 = 0xb2000)
    (sp : s.getReg .x2 = 0x18d0) (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ u, Prefix image h (stop l) s u 40 ∧ TracePrefix h (stop l) s u 40 [query (parent l) s] ∧
      Answered (parent l) s u (h (query (parent l) s)) := by
  obtain ⟨t,p,q,called⟩ := submit h pc ctrl more pair
  obtain ⟨run,op⟩ := called.packet_run sp
  have ok : Walk.short (before l) 17 t.pc := by rw [called.pc]; cases l <;> decide +kernel
  obtain ⟨r,d⟩ := (Walk.shorter l (before_old l) (before_new l) ok run le_rfl).2.sound h
  have code : CodeAt image (parent l).callback (packetCode (parent l)) :=
    (before_new l).2.2.1
  have atHash : (packet (parent l) t).pc = (parent l).callback + 68 := by cases l <;> rfl
  have go : ¬ stop l (packet (parent l) t) := by unfold stop; rw [atHash]; cases l <;> decide
  have fetchCall : fetch image (packet (parent l) t) = some (.base .ECALL) :=
    (CodeAt.fetch_at code 17 0x73 (by cases l <;> rfl) _ atHash).trans rfl
  have ask := Prefix.hash (h := h) go fetchCall op.mode op.valid
  have calls := TracePrefix.hash (h := h) go fetchCall op.mode op.valid
  rw [op.input] at ask calls
  exact ⟨_,(p.trans r).trans ask,(q.trans d).trans calls,called.answered _⟩

end Alias29.U2752.SignerLog.Scan.Offers
