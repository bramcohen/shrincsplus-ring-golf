import SignLogPathCalls2752
import SignLogLeafPrefix2752
import SignLowerStartup

/-! See docs/reduction/SignLogLeafPrefix2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer treePC resultPC)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

def entries : Direct.Windows :=
  [(0x3748,4),(0x3e08,33),(0x41ec,4),(0x491c,34),(0x4d18,4),(0x5420,34)]

theorem entry_valid : entries.all (Direct.valid (Direct.checked entries)) := by decide +kernel

variable {s t old decoded : MachineState} {l : Layer} {n c b : ℕ} {p : Place}

theorem ordinary_entry (h : Hash) (l : Layer) (here : Direct.inside entries s.pc)
    (run : Steps Signer.image s n c t) :
    Prefix image h (stop l) s t n ∧ TracePrefix h (stop l) s t n [] := by
  induction run with
  | refl => exact ⟨.refl,.refl⟩
  | @step s u t i n c op step _ ih =>
    have go : ¬ stop l s := by
      rintro (e|e|e) <;> rw [e] at here <;> cases l <;> exact absurd here (by decide)
    obtain ⟨same,check⟩ := Direct.fetched entry_valid here op
    have next : Direct.inside entries u.pc := by
      unfold Direct.checked at check
      split at check
      next e => exact absurd (isEcall_eq e) (ordinaryStep_ne_ecall step)
      next =>
        cases typ : classify i with
        | none => simp [typ] at check
        | some m =>
          rw [typ] at check
          rw [classify_sound typ] at step
          exact Direct.move (m := m) check step
    obtain ⟨x,y⟩ := ih next
    rw [Nat.add_comm n 1]
    exact ⟨(Prefix.ordinary (h := h) go same step).trans x,
      (TracePrefix.ordinary (h := h) go same step).trans y⟩

theorem leaf_open (h : Hash) (req : Attached.Route.Request retryExtra old decoded p n b l s) :
    ∃ t u j qs, Prefix image h (stop l) s u (4+j) ∧
      TracePrefix h (stop l) s u (4+j) qs ∧ qs.length = LowerLeaf.All.blocks l ∧
      j ≤ leafSteps l ∧ LowerFrames.Leaf l (resultPC l) s t ∧ Leaf.Built l h t u ∧
      u.pc = LowerFrames.resumePC l ∧ u.getReg .x2 = 0x18d0 ∧
      u.getMem 0xb2000 = resultPC l ∧ u.getMem 0xb2008 = s.getReg .x11 ∧ LowerFrame s u := by
  obtain ⟨t,run,entry⟩ := LowerFrames.entry req.pc
  rw [req.link] at entry
  have first : Direct.inside entries s.pc := by rw [req.pc]; cases l <;> decide
  obtain ⟨pre,empty⟩ := ordinary_entry h l first run
  have pc : t.pc = LowerLeaf.base l := by rw [entry.pc]; cases l <;> rfl
  have sp := (entry.kept .x2 (by decide)).trans req.base
  obtain ⟨u,qs,j,o,steps,trace,_,len,cap,frame,_,out⟩ := Leaf.build_prefix h pc sp
  have init : LowerFrame s t := by
    apply LowerFrame.of_full
    intro x hx
    have band := (away hx).2
    apply entry.mem <;> rintro rfl <;> exact absurd band (by decide)
  refine ⟨t,u,j,qs,pre.trans steps,empty.trans trace,len,cap,entry,out,?_,out.stack.trans sp,
    (out.fixed _ (by unfold LowerLeaf.All.Protected; decide)).trans entry.saved,
    (out.fixed _ (by unfold LowerLeaf.All.Protected; decide)).trans entry.index,init.trans frame⟩
  rw [out.pc,entry.ret]
  cases l <;> decide

end Alias29.U2752.SignerLog.Scan.PathWindow
