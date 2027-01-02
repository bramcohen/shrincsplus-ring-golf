import SignLogA5RootReload2752

/-! A nonzero cursor selects the saved chain at the next scan.
See SignLogA5RootReload2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.LogRows (OffCursor off_frames)
open Stores.Owner.Heap (PairedInventory)

open Alias29.U2752.LogHeads.Append (Chain pointer)
open Alias29.U2752.LogHeads.Scan (selected saved cur)
open Uniform2752.Digest (Place)
open TopSeek (Span field stateAddr incWord Write)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {s t u v : MachineState} {d : Height} {c : ℕ → ℕ} {q : Word} {xs : List Word}

theorem Active.scan (a : Active d s) (e : Stores.OwnerOffer.Entry (supply s))
    (chain : Chain s (field s 28) xs q)
    (ctrl : s.getReg .x3 = 0x100000) (sp : s.getReg .x2 = 0x18d0)
    (link : s.getMem 0x100000 = (rootTree d).link) :
    ScanCaller d (reload d s) ∧ Chain (reload d s) (Alias29.U2752.LogHeads.Scan.selected (reload d s)) xs q := by
  have span : Span (supply s) 32 := ⟨e.2.2,e.2.1.trans (by decide)⟩
  have same : saved (reload d s) = field s 28 := by
    change (s.getWord32 (s.getReg .x4+28)).zeroExtend 64 = _
    rw [field,TopSeek.word_eq_getWord32 (by rw [a.node]; decide)]
    rfl
  have nz : saved (reload d s) ≠ 0 := fun eq => a.live (same.symm.trans eq)
  refine ⟨⟨⟨a.run.2,a.node,rfl,?_,a.node.trans a.parent.symm,?_,?_⟩,a.parent,ctrl,link,sp⟩,?_⟩
  · exact span.load 24 (by decide) (by decide)
  · change accessValid (s.getReg .x4 + 28) 4 = true
    rw [a.node]; decide
  · exact fun bad => absurd bad nz
  · rw [Alias29.U2752.LogHeads.Scan.selected,if_neg nz,same]
    exact chain.keep rfl

theorem walk (h : Hash) (p : Place) (l : Active d s) (r : Active d t) :
    OwnerWalk h p s t (reload d s) (reload d t) 19 := by
  have keep (x : MachineState) : HeapOnly x (reload d x) := fun _ _ => rfl
  exact OwnerWalk.ordinary h p (keep s).stable (keep t).stable l.run.1 r.run.1 le_rfl le_rfl
    (by rw [l.run.2]; cases d <;> decide) (r.run.2.trans l.run.2.symm)

theorem Active.dry (l : Active d s) (h : Hash) : Dry h s (reload d s) 19 :=
  drySteps (Issue.OwnerExit.stopped h l.run.1 (by rw [l.run.2]; cases d <;> decide)) l.run.1

theorem advanced (node : s.getReg .x4 = 0x101040) (wr : Write s u (incWord s)) :
    OffCursor s u ∧ field u 24 = ((s.getReg .x13 + 1).truncate 32).zeroExtend 64 ∧
      field u 28 = 0 := by
  have addr : stateAddr s = 0x101058 := by rw [stateAddr,node]; rfl
  have store := wr.stored
  rw [incWord,addr] at store
  refine ⟨fun x hx => wr.keep x (by rw [addr]; exact hx),?_,?_⟩
  · rw [field,wr.frame,node]
    change (extractWord32 (u.getMem 0x101058) 0).zeroExtend 64 = _
    rw [store,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]
  · rw [field,wr.frame,node]
    change (extractWord32 (u.getMem 0x101058) 1).zeroExtend 64 = _
    rw [store,(WordMem.extractWord32_replaceWord32_same _ _).2]
    rfl

theorem emptyWalkDry (h : Hash) (p : Place) (inv : PairedInventory d c s t)
    (pc : s.pc = d.seek+204) (pc' : t.pc = d.seek+204)
    (node : s.getReg .x4 = 0x101040) (node' : t.getReg .x4 = 0x101040)
    (same : t.getReg .x13 = s.getReg .x13) :
    ∃ u v, OwnerWalk h p s t u v 4 ∧ Dry h s u 4 ∧ PairedInventory d c u v ∧ u.pc = d.seek ∧ v.pc = d.seek ∧
      Write s u (incWord s) ∧ Write t v (incWord t) ∧ field v 24 = field u 24 ∧
      field u 28 = 0 ∧ field v 28 = 0 := by
  obtain ⟨u,left,lu,a,_⟩ := advance pc node
  obtain ⟨v,right,rv,b,_⟩ := advance pc' node'
  obtain ⟨f,i,zero⟩ := advanced node a
  obtain ⟨g,j,zero'⟩ := advanced node' b
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by rw [lu]; cases d <;> decide
  have dry := drySteps (Issue.OwnerExit.stopped h left outside) left
  exact ⟨u,v,OwnerWalk.ordinary h p (cursorStable f) (cursorStable g) left right le_rfl le_rfl
    outside (rv.trans lu.symm),dry,off_frames f g inv,lu,rv,
    a,b,by rw [j,i,same],zero,zero'⟩

theorem emptyWalk (h : Hash) (p : Place) (inv : PairedInventory d c s t)
    (pc : s.pc = d.seek+204) (pc' : t.pc = d.seek+204)
    (node : s.getReg .x4 = 0x101040) (node' : t.getReg .x4 = 0x101040)
    (same : t.getReg .x13 = s.getReg .x13) :
    ∃ u v, OwnerWalk h p s t u v 4 ∧ PairedInventory d c u v ∧ u.pc = d.seek ∧ v.pc = d.seek ∧
      Write s u (incWord s) ∧ Write t v (incWord t) ∧ field v 24 = field u 24 ∧
      field u 28 = 0 ∧ field v 28 = 0 := by
  obtain ⟨u,v,walk,_,rest⟩ := emptyWalkDry h p inv pc pc' node node' same
  exact ⟨u,v,walk,rest⟩

#print axioms Active.scan
#print axioms walk
#print axioms advanced
#print axioms emptyWalk
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
