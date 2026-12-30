import SignLogParent2752

/-! See docs/reduction/SignLogNonroot2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC cut)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v z y x m w old decoded : MachineState} {l : Layer} {n b : ℕ} {p : Place} {h : Hash}

theorem MatchedPair.low (a : MatchedPair h l u s t z v y x m)
    (out : OwnerMatched.Inserted (seekPC l) (Tip.matched l) m w
      (h (OwnerMatched.request m)) 0 (parentMod l)) :
    w.getReg .x2 = s.getReg .x2 ∧ w.getMem 0xb2000 = s.getMem 0xb2000 ∧
      w.getMem 0x2008 = s.getMem 0x2008 := by
  refine ⟨out.controls.2.1.trans ((a.ordered.regs _ (by decide)).trans
    ((a.inserted.regs _ (by decide)).trans ((a.sibling.frame.regs _ (by decide)).trans
      ((a.next.regs _ (by decide)).trans ((a.saved.regs _ (by decide)).trans a.first.state))))),?_,?_⟩
  · have lo := (LogHeap.list_span (l := l) (j := LowerFrames.cut l/2) (by cases l <;> decide)).1
    refine (out.mem _ (by decide) ?_ (.inl ?_) (by intro j hj; omega)).trans
      (a.heap_at _ (by decide) (by decide) ?_ ?_ ?_)
    · rw [a.ordered.frame]
      cases l <;> decide
    · rw [a.empty.dest]
      omega
    all_goals cases l <;> decide
  · exact out.receipt.tree.trans ((a.mem _ (by cases l <;> decide)
      (by cases l <;> decide) (.inl (lt_of_lt_of_le (by decide) (right_span l).1))).trans
      (a.sibling.index.trans a.init.index.symm))

theorem open_parent (h : Hash) (req : Attached.Route.Request retryExtra old decoded p n b l s) :
    ∃ a u r t z v y x m w k qs, Prefix image h (stop l) s w k ∧
      TracePrefix h (stop l) s w k qs ∧
      qs.length = LowerLeaf.All.blocks l + LowerFrames.choose l 3 5 5 ∧
      k ≤ 4 + leafSteps l + 10 + setupCost l + 287 ∧
      LowerFrames.Leaf l (resultPC l) s a ∧ Leaf.Built l h a u ∧
      MatchedPair h l u r t z v y x m ∧
      OwnerMatched.Inserted (seekPC l) (Tip.matched l) m w
        (h (OwnerMatched.request m)) 0 (parentMod l) ∧
      w.pc = TopSeek.loc (seekPC l) 18 ∧ w.getReg .x2 = 0x18d0 ∧
      w.getMem 0xb2000 = resultPC l ∧ w.getMem 0x2008 = s.getReg .x11 ∧ LowerFrame s w := by
  obtain ⟨a,u,r,i,qs,p0,q0,len,cap,leaf,built,f,sp,link,idx,fr⟩ := open_tip h req
  obtain ⟨t,z,v,y,x,m,j,p1,q1,cost,d,fr'⟩ := first_pair h f
  obtain ⟨w,k,p2,q2,last,out,pc,frame⟩ := d.parent
  obtain ⟨stack,saved,tree⟩ := d.low out
  refine ⟨a,u,r,t,z,v,y,x,m,w,_,_,p0.trans (p1.trans p2),q0.trans (q1.trans q2),
    ?_,by omega,leaf,built,d,out,pc,stack.trans sp,saved.trans link,tree.trans idx,
    fr.trans (fr'.trans frame)⟩
  rw [List.length_append,len]
  cases l <;> rfl

end Alias29.U2752.SignerLog.Scan.PathWindow
