import SignLogA5WalkCover2752

/-! Extract a common prefix at a silent endpoint. See SignLogA5SimClose2752.md. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Asked (calls calls_bind calls_pure)
open SignerLog.Scan.TargetStages (common)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

namespace SignerLog.HT3Clear
variable {s : MachineState} {h : Hash} {k : Nat}

theorem restrictedTrace (h : Hash) (s : MachineState) (k : Nat) :
    ∃ n ≤ k, Prefix image h returnedPC s (evalWithAnswerFn h (Riscv.execute restricted k s)).state n ∧
      TracePrefix h returnedPC s (evalWithAnswerFn h (Riscv.execute restricted k s)).state n
        (calls h (Riscv.execute restricted k s)) := by
  induction k generalizing s with
  | zero => exact ⟨0,le_rfl,.refl,.refl⟩
  | succ k ih =>
    rw [Riscv.execute.eq_2 restricted s k]
    split
    · exact ⟨0,Nat.zero_le _,.refl,.refl⟩
    next op =>
      obtain ⟨go,installed⟩ := cutSite _ _ op
      have no : ¬ returnedPC s := fun e => go (.inr e)
      split
      next valid =>
        have ok : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true := by
          simpa using valid
        rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind]
        simp only [calls_bind,calls_pure,List.append_nil]
        obtain ⟨n,le,p,q⟩ := ih (writeHash s (h (hashInput s)))
        exact ⟨1+n,by omega,(Prefix.hash no installed ok.1 ok.2).trans p,
          (TracePrefix.hash no installed ok.1 ok.2).trans q⟩
      · split <;> exact ⟨0,Nat.zero_le _,.refl,.refl⟩
    next i _ op =>
      obtain ⟨go,installed⟩ := cutSite _ _ op
      have no : ¬ returnedPC s := fun e => go (.inr e)
      split
      · exact ⟨0,Nat.zero_le _,.refl,.refl⟩
      next t step =>
        rw [evalWithAnswerFn_bind]
        simp only [calls_bind,calls_pure,List.append_nil]
        obtain ⟨n,le,p,q⟩ := ih t
        exact ⟨1+n,by omega,(Prefix.ordinary no installed step).trans p,
          (TracePrefix.ordinary no installed step).trans q⟩

variable {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}

theorem silentSim (run : SimRun restricted s ideal k P)
    (endpc : ∀ t a c, P t a c → returnedPC t) :
    ExecSim (fun e a _ _ => ∃ c, P e.state a c) (Riscv.execute restricted k s) ideal := by
  have eq : ideal >>= pure = ideal := bind_pure ideal
  rw [← eq]
  apply run k le_rfl pure
  rintro t a c ⟨post,_⟩ _
  have miss : fetch restricted t = none := by
    by_contra live
    exact (forced live).1.beforeCut (.inr (endpc t a c post))
  cases k - c.steps with
  | zero => rw [Riscv.execute]; exact .pure ⟨c,post⟩
  | succ n => rw [Riscv.execute.eq_2,miss]; exact .pure ⟨c,post⟩

theorem commonSim (run : SimRun restricted s ideal k P)
    (endpc : ∀ t a c, P t a c → returnedPC t)
    (safe : ∀ q ∈ calls h ideal, common q) :
    ∃ t n c, CommonPrefix h s t n ∧ returnedPC t ∧ P t (evalWithAnswerFn h ideal) c := by
  have sim := silentSim run endpc
  obtain ⟨c,post⟩ := sim.eval h
  obtain ⟨n,_,path,trace⟩ := restrictedTrace h s k
  rw [Signer.HT3Marks.Ordered.simCalls sim h] at trace
  exact ⟨_,n,c,⟨path,_,trace,safe⟩,endpc _ _ c post,post⟩

#print axioms restrictedTrace
#print axioms silentSim
#print axioms commonSim
end SignerLog.HT3Clear

namespace LogCap.BootProof
open SignerLog.HT3Clear (restricted CommonPrefix returnedPC dualTrace commonSim)
open Alias29.Images.FieldTree (Node)
open Signer.Scan (chosenPair)

theorem agreementFromSim {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    {s : MachineState} {i k : Nat}
    (entry : CommonPrefix h (Signer.Entry.treeState (tailEntry sk m)) s i)
    (run : SimRun restricted s ideal k P)
    (endpc : ∀ t a c, P t a c → returnedPC t)
    (safe : ∀ q ∈ calls h ideal, common q)
    (success : ∀ t c, P t (evalWithAnswerFn h ideal) c → t.getReg .x10 ≠ 0 ∧ chosenPair t = p) :
    TopAgreement sk m h p := by
  obtain ⟨t,n,c,walk,pc,post⟩ := commonSim run endpc safe
  obtain ⟨hit,pair⟩ := success t c post
  obtain ⟨path,qs,trace,safe⟩ := entry.trans walk
  obtain ⟨_,v,k,_,back,cap,priced,_⟩ := pricedReturn sk m h
  have ref := (dualTrace priced).2.1
  have a := path.finish (.inl pc) (show i+n ≤ i+n+k by omega)
  have b := ref.finish (.inl back.2.1) (show k ≤ i+n+k by omega)
  have len : i+n = k := congrArg Prod.snd (a.symm.trans b)
  have room : i+n ≤ CYCLE_LIMIT := len.le.trans (cap.trans (by decide +kernel))
  have state : (evalWithAnswerFn h (topCall sk m)).1 = t :=
    congrArg Prod.fst (path.finish (.inl pc) room)
  have list : calls h (topCall sk m) = qs := trace.finish (.refl _) pc room
  refine ⟨?_,?_,?_⟩
  · rw [state]; exact hit
  · rw [state]; exact pair
  · rw [list]; exact safe

#print axioms agreementFromSim
end LogCap.BootProof
end Alias29.U2752
