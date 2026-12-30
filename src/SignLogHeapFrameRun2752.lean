import SignLogHeapSearchDet2752
import SignLogHeapStepFrame2752

/-! A live prefix charged to ledger differences. See SignLogStepFrame2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {l : Layer} {I : Inputs} {H : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}

def FrameRules (l : Layer) (I : Inputs) (h : Hash) (Offer : Heap → MachineState → Prop)
    (Inv : Heap → Ledger → Prop) : Prop :=
  ∀ c s, RealS l I Offer Inv c s → c.phase ≠ .stopped → FrameDet l I h Offer Inv c s

theorem frame_prefix (rules : FrameRules l I h Offer Inv) (n : ℕ) (c : Config)
    (r : RealS l I Offer Inv c s)
    (live : ∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) :
    ∃ t k, RealS l I Offer Inv ((succ l I h)^[n] c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h c n) ∧
      StepFrame h s t (trail l I h c n) (((succ l I h)^[n] c).L.steps - c.L.steps) ∧
      k + c.L.steps ≤ ((succ l I h)^[n] c).L.steps := by
  induction n generalizing c s with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.sub_self]
    exact ⟨s,0,r,Prefix.refl,TracePrefix.refl,StepFrame.refl h s,by simp⟩
  | succ n ih =>
    obtain ⟨_,u,i,ru,p,q,a,le⟩ := rules c s r (live 0 (by omega))
    have tail : ∀ m < n, ((succ l I h)^[m] (succ l I h c)).phase ≠ .stopped := by
      intro m hm
      rw [← Function.iterate_succ_apply]
      exact live (m+1) (by omega)
    obtain ⟨t,j,rt,p',q',b,le'⟩ := ih _ ru tail
    rw [Function.iterate_succ_apply,trail]
    refine ⟨t,i+j,rt,p.trans p',q.trans q',?_,by omega⟩
    exact (a.trans b).weaken (by omega)

theorem search_frame_of_rules (B : Books l Inv) (rules : FrameRules l I h (RootHit l I) Inv)
    (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none) :
    ∃ n t k, ((succ l I h)^[n] ⟨H,.seek,L⟩).phase = .stopped ∧
      (∀ m < n, ((succ l I h)^[m] ⟨H,.seek,L⟩).phase ≠ .stopped) ∧
      Outcome l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t ∧
      Inv ((succ l I h)^[n] ⟨H,.seek,L⟩).H ((succ l I h)^[n] ⟨H,.seek,L⟩).L ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h ⟨H,.seek,L⟩ n) ∧
      StepFrame h s t (trail l I h ⟨H,.seek,L⟩ n)
        (((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps - L.steps) ∧
      k + L.steps ≤ ((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps := by
  obtain ⟨n,_,_,dn,mn,_⟩ := search_det (h := h) B at0 inv sh
  obtain ⟨t,k,r,p,tr,frame,b⟩ := frame_prefix (s := s) rules n ⟨H,.seek,L⟩
    ⟨⟨at0,inv,sh⟩,fun e => by cases e⟩ mn
  obtain ⟨o,iv⟩ := stopped_out dn r
  exact ⟨n,t,k,dn,mn,o,iv,p,tr,frame,b⟩

theorem search_det_frame (B : Books l Inv) (h : Hash)
    (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none) :
    ∃ n t k, ((succ l I h)^[n] ⟨H,.seek,L⟩).phase = .stopped ∧
      (∀ m < n, ((succ l I h)^[m] ⟨H,.seek,L⟩).phase ≠ .stopped) ∧
      Outcome l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t ∧
      Inv ((succ l I h)^[n] ⟨H,.seek,L⟩).H ((succ l I h)^[n] ⟨H,.seek,L⟩).L ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h ⟨H,.seek,L⟩ n) ∧
      StepFrame h s t (trail l I h ⟨H,.seek,L⟩ n)
        (((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps - L.steps) ∧
      k + L.steps ≤ ((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps :=
  search_frame_of_rules B (step_frame B (fun _ _ x => x)) at0 inv sh

theorem step_paid (B : Books l Inv) (offer : ∀ H t, RootHit l I H t → Offer H t)
    (c : Config) (s : MachineState) (r : RealS l I Offer Inv c s)
    (nd : c.phase ≠ .stopped) :
    ∃ t k d, RealS l I Offer Inv (succ l I h c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (queries l I h c) ∧
      StepFrame h s t (queries l I h c) d ∧
      k + c.L.steps ≤ (succ l I h c).L.steps ∧ d + c.L.steps ≤ (succ l I h c).L.steps := by
  obtain ⟨_,t,k,real,p,q,f,b⟩ := step_frame (h := h) B offer c s r nd
  exact ⟨t,k,_,real,p,q,f,b,by omega⟩

theorem search_det_paid (B : Books l Inv) (h : Hash)
    (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none) :
    ∃ n t k d, ((succ l I h)^[n] ⟨H,.seek,L⟩).phase = .stopped ∧
      (∀ m < n, ((succ l I h)^[m] ⟨H,.seek,L⟩).phase ≠ .stopped) ∧
      Outcome l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t ∧
      Inv ((succ l I h)^[n] ⟨H,.seek,L⟩).H ((succ l I h)^[n] ⟨H,.seek,L⟩).L ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h ⟨H,.seek,L⟩ n) ∧
      StepFrame h s t (trail l I h ⟨H,.seek,L⟩ n)
        d ∧
      d + L.steps ≤ ((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps ∧
      k + L.steps ≤ ((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps := by
  obtain ⟨n,t,k,dn,mn,o,iv,p,tr,f,b⟩ := search_det_frame B h at0 inv sh
  exact ⟨n,t,k,_,dn,mn,o,iv,p,tr,f,by omega,b⟩

#print axioms step_paid
#print axioms search_det_paid
#print axioms search_det_frame
#print axioms frame_prefix
#print axioms search_frame_of_rules
end Alias29.U2752.LogHeap.Logical.Traverse
