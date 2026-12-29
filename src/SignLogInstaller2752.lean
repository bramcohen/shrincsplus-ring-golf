import SignLogHeapTip2752

/-! See docs/reduction/SignLogInstaller2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)
open LowerFrames (start base seekPC length joins)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s t u old decoded : MachineState} {l : Layer} {n b : ℕ} {p : Place}

theorem setup_frame (exit : LogHeap.Exit l s t) (mem : u.mem = t.mem) :
    LowerFrame s u := by
  apply LowerFrame.of_full
  intro a hx
  have band := (away hx).2
  have out : a.toNat < base 1 ∨ base (length l + 1) ≤ a.toNat := by
    have low : 0x70000 ≤ base 1 := by decide
    have high : base (length l + 1) ≤ 0xff6000 := by cases l <;> decide
    omega
  exact (congrFun mem a).trans (exit.heap.outside a out)

def setupCost (l : Layer) := 13 + 74 * length l + (13 + (18 * joins l + 6))

theorem setup_prefix (h : Hash) (port : Ports l s t) :
    ∃ u k c, Steps image t k c u ∧ k ≤ c ∧ c ≤ setupCost l ∧
      Prefix image h (stop l) t u k ∧ TracePrefix h (stop l) t u k [] ∧
      LogHeap.First l s u ∧ LowerFrame t u := by
  have one : ∀ v : MachineState, (LowerFrames.start l).toNat ≤ v.pc.toNat →
      v.pc.toNat < (LowerFrames.start l).toNat + 4 * (LogHeap.words l).length → ¬ stop l v := by
    intro v lo hi
    rw [LogHeap.code_length] at hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have two : ∀ v : MachineState, (seekPC l).toNat ≤ v.pc.toNat →
      v.pc.toNat < (seekPC l).toNat + 4 * (LogHeap.Seek.words l).length → ¬ stop l v := by
    intro v lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨r,k,c,run,q,kc,cc,exit⟩ := LogHeap.install (LogHeap.installed l) port.pc one
  obtain ⟨u,walk,y,first,mem⟩ := LogHeap.first_run (LogHeap.Seek.installed l) two port exit
  obtain ⟨a,d⟩ := q.sound h
  obtain ⟨f,g⟩ := y.sound h
  exact ⟨u,_,_,run.trans walk,Nat.add_le_add_right kc _,Nat.add_le_add_right cc _,
    a.trans f,d.trans g,first,setup_frame exit mem⟩

theorem open_tip (h : Hash) (req : Attached.Route.Request retryExtra old decoded p n b l s) :
    ∃ a t v k qs, Prefix image h (stop l) s v k ∧ TracePrefix h (stop l) s v k qs ∧
      qs.length = LowerLeaf.All.blocks l ∧ k ≤ 4 + leafSteps l + 10 + setupCost l ∧
      LowerFrames.Leaf l (resultPC l) s a ∧ Leaf.Built l h a t ∧ LogHeap.First l t v ∧
      v.getReg .x2 = 0x18d0 ∧ v.getMem 0xb2000 = resultPC l ∧
      v.getMem 0x2008 = s.getReg .x11 ∧ LowerFrame s v := by
  obtain ⟨a,t,u,j,qs,x,y,len,cap,lead,out,port,_,_,_,fr⟩ := open_ports h req
  obtain ⟨v,k,c,_,kc,cc,run,trace,first,last⟩ := setup_prefix h port
  have stack : t.getReg .x2 = 0x18d0 :=
    out.stack.trans ((lead.kept .x2 (by decide)).trans req.base)
  have saved : t.getMem 0xb2000 = resultPC l :=
    (out.fixed _ (by unfold LowerLeaf.All.Protected; decide)).trans lead.saved
  have idx : t.getMem 0xb2008 = s.getReg .x11 :=
    (out.fixed _ (by unfold LowerLeaf.All.Protected; decide)).trans lead.index
  exact ⟨a,t,v,_,qs,x.trans run,by simpa only [List.append_nil] using y.trans trace,
    len,by omega,lead,out,first,first.state.trans stack,
    (first.mem _ (by decide) (by decide) (.inr (by cases l <;> decide))).trans saved,
    first.index.trans idx,fr.trans last⟩

end Alias29.U2752.SignerLog.Scan.PathWindow
