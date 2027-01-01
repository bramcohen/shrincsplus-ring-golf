import SignLogRetainedMarks2752

/-! See SignLogRetainedMarks2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open LowerLeaf (chains rounds slot markAddr slot_lt mark_nat buf_range earlierMark
  AtMark Turn ViaMarks Body Chain Via SmallAcc)
open LeafMark (live endpointAddr)
open PairWrite (Node Ends)
variable {l : Layer} {d k j n : ℕ} {s t u v : MachineState} {h : Hash}
  {F : ℕ → Node → Node} {P : MachineState → Prop} {X Z : Node}

def SavedRuns (l : Layer) (d : ℕ) (F : ℕ → Node → Node) (s : MachineState) (Z : Node) :=
  ∀ j, j ≤ rounds l → ∃ U,
    MarkRead l s (slot l d j) U ∧ SuffixRun F j (rounds l-j) U Z

theorem MarkLaw.body (law : MarkLaw l h d P F) (hd : d < chains l)
    (q : Body l h 0 d s t) (p : P s) (a : SmallAcc s) :
    ∃ Z, EndRead t d Z ∧ SavedRuns l d F t Z := by
  obtain ⟨X,first⟩ := initialLive a
  obtain ⟨u,v,path,_,effect,regs,out⟩ := q.path
  obtain ⟨Z,last,_,marks⟩ := law.suffix hd path p first
  obtain ⟨lo,mid,hi⟩ := FoldRound.Represents.parts last
  refine ⟨Z,⟨out.lo.trans ((regs _ (by decide)).trans lo),
    out.mid.trans ((regs _ (by decide)).trans mid),out.hi.trans ((regs _ (by decide)).trans hi)⟩,?_⟩
  intro j hj
  have atV : ∃ U, MarkRead l v (slot l d j) U ∧ SuffixRun F j (rounds l-j) U Z := by
    rcases Nat.eq_or_lt_of_le hj with eq|lt
    · subst j
      obtain ⟨x,y,z⟩ := effect.value rfl
      refine ⟨Z,MarkRead.save last x y z,?_⟩
      rw [Nat.sub_self,SuffixRun]
    · obtain ⟨U,cell,run⟩ := marks j (Nat.zero_le _) lt
      refine ⟨U,cell.move ?_,run⟩
      intro off bound
      apply effect.frame
      intro _
      rw [mark_nat l (slot_lt hd hj) off bound]
      unfold slot
      omega
  obtain ⟨U,cell,run⟩ := atV
  refine ⟨U,cell.move ?_,run⟩
  intro off bound
  apply out.bank hd
  rw [mark_nat l (slot_lt hd hj) off bound]
  have := buf_range l
  omega

theorem SavedRuns.after (a : SavedRuns l d F s Z) (hd : d < chains l)
    (rest : Via l h 0 n (d+1) s t) : SavedRuns l d F t Z := by
  intro k hk
  obtain ⟨U,cell,run⟩ := a k hk
  refine ⟨U,cell.move ?_,run⟩
  intro p hp
  have before : slot l d k < slot l (d+1) 0 := by
    cases l <;> simp only [slot,rounds,LowerLeaf.width] at hk ⊢ <;> omega
  apply rest.frame _ (earlierMark l (slot_lt hd hk) before p hp)
  rw [mark_nat l (slot_lt hd hk) p hp]
  have := buf_range l
  unfold LowerLeaf.awayEnd
  omega

theorem EndRead.after (a : EndRead s d Z) (hd : d < chains l)
    (rest : Via l h 0 n (d+1) s t) : EndRead t d Z := by
  have small := hd.trans_le (LowerLeaf.max_chains l)
  have eq (c : Word) (hc : c ∈ ([0,8,16] : List Word)) :
      t.getMem (endpointAddr d + c) = s.getMem (endpointAddr d + c) := by
    obtain ⟨addr,bound⟩ := LowerLeaf.ep_small small hc
    have buf := buf_range l
    apply rest.frame
    · unfold LowerLeaf.unaffected LowerLeaf.awayPacket
      omega
    · unfold LowerLeaf.awayEnd
      omega
  have e := eq 0 (by decide)
  rw [BitVec.add_zero] at e
  exact ⟨e.trans a.low,(eq 8 (by decide)).trans a.middle,(eq 16 (by decide)).trans a.high⟩

#print axioms SavedRuns

#print axioms MarkLaw.body
#print axioms SavedRuns.after
#print axioms EndRead.after
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
