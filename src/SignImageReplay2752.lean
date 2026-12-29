import SignImageStages2752

/-! Replay and tail coverage for the concrete image segments.
See docs/reduction/SignAddressStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.ImageStages
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752.KeygenPath (queryTrace)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.SignRows (Within within_bind within_pure)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
attribute [local irreducible] message upper segment

theorem trace_within {α : Type} (p : OracleComp HashSpec α) (h : Hash) (A : Set Query)
    (bound : ∀ q ∈ queryTrace h p, q ∈ A) : Within A h p := by
  induction p using OracleComp.inductionOn with
  | pure x => trivial
  | query_bind q k ih =>
    change ∀ x ∈ q :: queryTrace h (k (h q)), x ∈ A at bound
    exact show q ∈ A ∧ Within A h (k (h q)) from
      ⟨bound q (List.mem_cons_self ..),
        ih (h q) (fun x hx => bound x (List.mem_cons_of_mem _ hx))⟩

theorem tree_within {L : Type} {v : MachineState} {g : Hash} {p : Place}
    {ls : List Attached.Layer} {l : Attached.Layer} {h : Hash} {A : Set Query}
    (bound : ∀ q ∈ queryTrace h (upper v g p ls l), q ∈ A) :
    Within A h (tree (L := L) v g p ls l) := by
  unfold tree
  apply within_bind
  · exact SignRows.Record.within (trace_within _ _ _ bound) g
  · exact within_pure _ _ _

variable {D : Finset Query} (v s : MachineState) (C : Set D) (R : ℕ → Place → Set D)

/-- Trace inclusions at the table, before adding the recorder and leaf projection. -/
structure TraceFacts : Prop where
  ht2 : ∀ (x : RetryPrefix.Env D (2^25)) (p : Place),
    ∀ q ∈ queryTrace (RetryPrefix.table s x) (upper v (fun _ => 0) (0,0,0,p.2.2.2) [] .ht2),
      q ∈ liftD (C ∪ R 3 p)
  ht1 : ∀ (x : RetryPrefix.Env D (2^25)) (p : Place) (g : Hash),
    ∀ q ∈ queryTrace (RetryPrefix.table s x) (upper v g (0,0,p.2.2) [.ht2] .ht1),
      q ∈ liftD (C ∪ R 3 p ∪ R 2 p)
  ht0 : ∀ (x : RetryPrefix.Env D (2^25)) (p : Place) (g : Hash),
    ∀ q ∈ queryTrace (RetryPrefix.table s x) (upper v g (0,p.2) [.ht2,.ht1] .ht0),
      q ∈ liftD (C ∪ R 3 p ∪ R 2 p ∪ R 1 p)
  noMsgC : ∀ d ∈ C, d.val ∉ Set.range (message s)
  noMsgR : ∀ k p, ∀ d ∈ R k p, d.val ∉ Set.range (message s)

variable {v s C R}

theorem TraceFacts.regions (w : TraceFacts v s C R) : (program v).Regions s C R where
  top x p := tree_within (w.ht2 x p)
  middle x p g := tree_within (w.ht1 x p g)
  bottom x p g := tree_within (w.ht0 x p g)
  noMsgC := w.noMsgC
  noMsgR := w.noMsgR

theorem TraceFacts.replay (w : TraceFacts v s C R) :
    ReplayFacts s (visit v) (S v) C R :=
  (program v).replay s C R w.regions

theorem TraceFacts.cover (w : TraceFacts v s C R)
    (mark : Digest.Mark) (lost : OracleComp HashSpec Bool)
    (rows : ∀ (n k : ℕ) (fs : History Place) (x : RetryPrefix.Env D (2^25)),
      ReadyPhys s mark (visit v) (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (n+1) (k+1) fs x →
      ∀ a p, selectPhys mark fs a = some p →
        StageRows (s := s) (S := S v) (C := C) (R := R) n fs x a p) :
    RowsCover2752 s mark (visit v) lost C R :=
  rowsCover_of_tail w.replay (tail_of_stageRows rows)

end
end Alias29.U2752.Signer.Scan.ImageStages
