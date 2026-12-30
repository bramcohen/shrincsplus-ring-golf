import SignLogA5ReachHead2752
import SignLogA5ProbePair2752

/-! Charge both append exits. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (bump)
open Cache (Slot)
open Reserve (rank heapBlocks suffix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {x : Paid} {h : Height} {s a : MachineState} {A c : ℕ → ℕ}
    {L : Finset (Slot h)} {j n k r : ℕ}

open Attached.Route (height)
open RowWindow (Charge)
open OwnerMatched (request)
open Alias29.U2752.LogHeads.Append (Accept)
open Stores.Owner.LogRows (committed)

theorem indexedRun (eq : h = height x.p) (fr : frame x s)
    (cut : MatchCut x A c L s s j n k r) (child : j = 2 ∨ j = 3) :
    ∃ u, Charge x.h s u 1 2630 ∧
      (exitAt x u ∨ (StableWords s u ∧ IndexedPair h A c L x.p s s u u j n (k+r+1))) := by
  have w := cut.both
  obtain ⟨_,_,l,_⟩ := cut.rows
  obtain ⟨i,enter,st⟩ := cut.stage child
  have tables := w.dir.pending w.ctx.desc st l.space l.space
  obtain ⟨items,ends,table,live⟩ := tables j child
  have head := headUpdate w.heads st.left.unchanged
  obtain ⟨u,walk,lu,out,yes,no⟩ := physicalHead x.h head st.sound.book.frames child
    st.first st.left.roomAfter table (fun i y hy => (live i y hy).index st.sound.book.left child)
  have stable := st.left.stable.trans lu.stable
  by_cases accept : Accept i (items (childTag (x.h (request s)))) 256
  · obtain ⟨pc,changed⟩ := yes accept
    obtain ⟨save,pair⟩ := st.accepted x.h l l cut.draw head tables table live lu lu out accept pc changed
    have bound : j < 128 := by omega
    have left := saveAfter st.first bound out.left lu
      (st.left.active (l.active cut.hi)).pass st.left.roomAfter pc
    have steps := commitSteps left bound
    have pre := Issue.OwnerExit.stopped x.h steps (by
      change ¬ Direct.inside Issue.OwnerExit.windows (h.seek+72)
      cases h <;> decide)
    have paid : Charge x.h u (committed h u) 0 3 :=
      ⟨fun _ post => .steps steps (.next post),3,pre,le_rfl⟩
    exact ⟨_,(enter.trans walk).trans paid,.inr ⟨stable.trans save.left,pair⟩⟩
  · have miss := st.left.miss eq w.ctrl (l.active cut.hi) lu out.left (no accept).1
    obtain ⟨fu,_,_⟩ := stableFrame fr stable miss.stack
    obtain ⟨v,tail,exit⟩ := physicalMiss miss fu
    exact ⟨v,(enter.trans walk).trans tail,.inl exit⟩

#print axioms indexedRun
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
