import SignLogA5ReachReserve2752

/-! Separating local seek transitions from callback accounting. See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree query)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open SignerLog.Refusal (Row)
open SignerLog.Scan (failedStage)
open SignerLog.Scan.TargetStages.RowWindow (Charge Spends)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

abbrev Checkpoints := ℕ → ℕ → MachineState → Prop

def LocalOffer (h : Hash) (S : Checkpoints) (b o : ℕ) (v : MachineState) : Prop :=
  ∃ (l : Tree) (r : Row), Ready l v ∧ failedStage r = .owner ∧ l.link = r.caller ∧
    ∀ y, Done l v y (h (query v)) →
      (Resume l v y → S b o y) ∧ (y.getReg .x10 = 1 → SelectedReturn y)

def LocalSeek (h : Hash) (F E : MachineState → Prop) (S : Checkpoints) : Prop :=
  ∀ b o x, S b o x → F x → pad x < 14 → ∃ v c d, Charge h x v c d ∧
    ((E v ∧ c ≤ b ∧ d ≤ o) ∨
      (F v ∧ slots v = slots x ∧ pad v = pad x ∧
        ∃ b' o', c+b' ≤ b ∧ d+o' ≤ o ∧
          ((S b' o' v ∧ b'+o' < b+o) ∨ LocalOffer h S b' o' v)))

def Lifted (F : MachineState → Prop) (S : Checkpoints) (B O : ℕ) (x : MachineState) : Prop :=
  ∃ b o, S b o x ∧ F x ∧ pad x < 14 ∧ b + slots x ≤ B ∧ o + cycleCredit x ≤ O

variable {z tree : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {S : Checkpoints}

theorem LocalSeek.lift (step : LocalSeek h (OwnerFrame z tree h mark fs i j p)
    (CallerExit z tree h mark fs i j p) S) :
    Spends h (Lifted (OwnerFrame z tree h mark fs i j p) S) (Endpoint z tree h mark fs i j p) := by
  rintro B O x ⟨b,o,state,frame,small,blocks,cycles⟩
  obtain ⟨v,c,d,run,stop|more⟩ := step b o x state frame small
  · exact ⟨v,c,d,run,.inl ⟨.inl stop.1,by omega,by omega⟩⟩
  obtain ⟨fv,num,refusals,b',o',bc,oc,branch⟩ := more
  have same : cycleCredit v = cycleCredit x := by rw [cycleCredit,cycleCredit,credit,credit,num,refusals]
  have low : pad v < 14 := by omega
  rcases branch with ⟨next,lt⟩|⟨l,r,ready,owner,link,handle⟩
  · exact ⟨v,c,d,run,.inr ⟨b'+slots v,o'+cycleCredit v,
      ⟨b',o',next,fv,low,le_rfl,le_rfl⟩,by omega,by omega,by omega⟩⟩
  have pos := ready.positive
  obtain ⟨y,e,call,cap,fy,out⟩ := ready.cycleStep low fv owner link
  refine ⟨y,c+1,d+e,run.trans call,?_⟩
  rcases out with exit|⟨done,resume,cost,debit,ok⟩|⟨done,hit,_⟩
  · exact .inl ⟨.inl exit,by omega,by omega⟩
  · exact .inr ⟨b'+slots y,o'+cycleCredit y,
      ⟨b',o',(handle y done).1 resume,fy,ok,le_rfl,le_rfl⟩,by omega,by omega,by omega⟩
  · exact .inl ⟨.inr ((handle y done).2 hit),by omega,by omega⟩

#print axioms LocalSeek.lift
end Alias29.U2752.LogCap.OwnerPass
