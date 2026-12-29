import SignTargetStages2752
import SignTargetRegions2752
import SignImageReplay2752

/-! The two consumers of the output-only stage program. See SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752.KeygenPath (queryTrace)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.SignRows (Within within_bind within_pure)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open ShrincsGolfCandidate.Match
open ShrincsGolfCandidate.S2795.Machine.Base (ExecCost)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
attribute [local irreducible] message run

theorem fromLeaf_within {L : Type} {f : L → OracleComp HashSpec (MachineState × ExecCost)}
    {base : L} {l : Attached.Layer} {h : Hash} {A : Set Query}
    (bound : ∀ q ∈ queryTrace h (f base), q ∈ A) :
    Within A h (fromLeaf f base l) := by
  unfold fromLeaf
  apply within_bind
  · exact SignRows.Record.within (ImageStages.trace_within _ _ _ bound) _
  · exact within_pure _ _ _

variable {D : Finset Query} (v s : MachineState) (extra : Set D)

/-- Physical HASH packet obligations, stated only on the three representative runs. -/
structure Packets : Prop where
  ht2 : ∀ (x : RetryPrefix.Env D (2^25)) (p : Place),
    ∀ q ∈ queryTrace (RetryPrefix.table s x) (run v .ht2 0 (0,0,0,p.2.2.2)),
      q ∈ liftD (C s extra ∪ R D 3 p)
  ht1 : ∀ (x : RetryPrefix.Env D (2^25)) (p : Place) (t : ℕ),
    ∀ q ∈ queryTrace (RetryPrefix.table s x) (run v .ht1 t (0,0,p.2.2)),
      q ∈ liftD (C s extra ∪ R D 3 p ∪ R D 2 p)
  ht0 : ∀ (x : RetryPrefix.Env D (2^25)) (p : Place) (t : ℕ),
    ∀ q ∈ queryTrace (RetryPrefix.table s x) (run v .ht0 t (0,p.2)),
      q ∈ liftD (C s extra ∪ R D 3 p ∪ R D 2 p ∪ R D 1 p)

variable {v s extra}

theorem Packets.regions (w : Packets v s extra) (fixed : Fixed s extra) :
    (program v).Regions s (C s extra) (R D) where
  top x p := fromLeaf_within (f := fun c => run v .ht2 0 (0,0,c,p.2.2.2))
    (base := 0) (l := .ht2) (w.ht2 x p)
  middle x p t := fromLeaf_within (f := fun b => run v .ht1 t (0,b,p.2.2))
    (base := 0) (l := .ht1) (w.ht1 x p t)
  bottom x p t := fromLeaf_within (f := fun a => run v .ht0 t (a,p.2))
    (base := 0) (l := .ht0) (w.ht0 x p t)
  noMsgC := fixed.noMsgC
  noMsgR := noMsgR s

theorem Packets.replay (w : Packets v s extra) (fixed : Fixed s extra) :
    ReplayFacts s (visit v) (S v) (C s extra) (R D) :=
  (program v).replay s _ _ (w.regions fixed)

theorem Packets.cover (w : Packets v s extra) (fixed : Fixed s extra)
    (mark : Digest.Mark) (lost : OracleComp HashSpec Bool)
    (rows : ∀ (n k : ℕ) (fs : History Place) (x : RetryPrefix.Env D (2^25)),
      ReadyPhys s mark (visit v) (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (n+1) (k+1) fs x →
      ∀ a p, selectPhys mark fs a = some p →
        StageRows (s := s) (S := S v) (C := C s extra) (R := R D) n fs x a p) :
    RowsCover2752 s mark (visit v) lost (C s extra) (R D) :=
  rowsCover_of_tail (w.replay fixed) (tail_of_stageRows rows)

/-- The same visit used at the pair cut in the physical cost proof. -/
theorem paid {sk : SecretKey} {m : Message} {T : Tariff} {mark : Digest.Mark} {h : Hash}
    (work : VisitData.StageTasks (program v) T (initialState images2752 .sign (sk,m)) h mark m) :
    let z := initialState images2752 .sign (sk,m)
    PaidOnly z h mark (VisitData.inv z h mark)
      (bridge2 T mark (visit v) m z (SaltWire.hide z h)) := by
  have loaded := (Alias29.Images.StartupGuard.initial_inputs images2752 sk m rfl rfl
    layout_ok size_lt_limit).message
  exact VisitData.paid (input := (sk,m)) (work.pair loaded).remaining

end
end Alias29.U2752.Signer.Scan.TargetStages
