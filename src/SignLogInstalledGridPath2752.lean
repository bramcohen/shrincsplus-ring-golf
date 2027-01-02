import SignLogInstalledGridDraw2752
import HonestQueryExtension
import EveryMessageUniv
import HonestSuccessReadback

/-! A kept capped run cannot reject. Reduce the remaining sign comparison
to a common payload for the service and this execution. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.U2752
open _root_.Alias29.Contest (footprint extend eval_on_footprint machinePrograms Programs)
open _root_.Uniform2752.Machine.Retained (failed)
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 30000
attribute [local irreducible] footprint

private theorem allHonest (S : Submission) (D : Finset Query) (sk : SecretKey) (h : Hash)
    (cov : footprint (liftM (S.everyMessageSucceeds sk) : OracleComp World Bool) ⊆ D)
    (ok : ¬ failed S D sk (fun e => h e.val)) :
    ∀ m, (evalWithAnswerFn h (S.honest sk m)).success = true := by
  let g := extend D ∅ (fun e => h e.val)
  have same : evalWithAnswerFn h (S.everyMessageSucceeds sk) =
      evalWithAnswerFn g (S.everyMessageSucceeds sk) := by
    apply eval_on_footprint
    intro q hq
    unfold g extend
    rw [dif_pos (cov hq)] <;> rfl
  apply (S.every_true_iff h sk).mp
  rw [same]
  exact (S.every_true_iff g sk).mpr (not_not.mp ok)

private theorem actualOutput (S : Submission) (sk : SecretKey) (h : Hash) (m : Message)
    (ok : (evalWithAnswerFn h (S.honest sk m)).success = true) :
    (S.exec h .sign (sk,m)).exit = .success ∧
    evalWithAnswerFn h (machinePrograms S .sign (sk,m)) =
      some (Riscv.readBuffer (S.exec h .sign (sk,m)).state S.layout.signature S.sizes.signature) := by
  obtain ⟨_,_,_,⟨exitOk,_⟩,_⟩ := (S.honest_success_iff_readback h sk m).mp ok
  refine ⟨exitOk, ?_⟩
  rw [machinePrograms, evalWithAnswerFn_map]
  exact (S.run_sign_output_eq_some_iff h (sk,m) _).mpr ⟨exitOk,rfl⟩

variable {Ω K V : Type} {N : ℕ} {D : Finset Query}
  (B : Draw Ω K V N D) (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
  (u : {w // B.usable w}) (i j : Half)

theorem Draw.readback (cov : footprint (liftM (SignerLog.sub.everyMessageSucceeds (key i j)) :
      OracleComp World Bool) ⊆ D) (keep : B.keep a Q u.val i j) (m : Message) :
    (SignerLog.sub.exec (B.oracle u i j) .sign (key i j,m)).exit = .success ∧
    evalWithAnswerFn (B.oracle u i j) (machinePrograms SignerLog.sub .sign (key i j,m)) =
      some (readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign
        (SignerLog.sub.exec (B.oracle u i j) .sign (key i j,m)).state) := by
  have h := keep.1
  rw [Draw.lastTable, dif_pos u.property] at h
  exact actualOutput SignerLog.sub _ _ m
    (allHonest SignerLog.sub D (key i j) (B.oracle u i j) cov h m)

private theorem response_step {sz : Sizes} (pg : Programs sz) (sk : SecretKey)
    (h : Hash) (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    (m : Message) (k : Option (Signature sz) → Raw sz Bool)
    (es : History sz) (rel : K × Coord → Bool)
    (agree : p.sign es m (PublicRun.visible x (fun j => rel j || p.grant es m j)) =
      evalWithAnswerFn h (pg .sign (sk,m))) :
    ¬ Diff pg sk h p t x ((Raw.sign m k,es),rel) := by
  rw [Diff, not_not]
  let actual := evalWithAnswerFn h (pg .sign (sk,m))
  let merged := fun j => rel j || p.grant es m j
  let reply := p.sign es m (PublicRun.visible x merged)
  change ((k actual,Event.issue m actual :: es),merged) =
    ((k reply,Event.issue m reply :: es),merged)
  change reply = actual at agree
  rw [agree]

abbrev Draw.served := gridServiceP B.layer B.suffix u

/-- At a sign, use the current grant, not the preceding release mask.
The encoding can include the selected salt and the successful payload. -/
def Draw.commonPack {Y : Type} (encode : Y → Bytes SignerLog.sub.sizes.signature)
    (n : ℕ) : Prop :=
  ∀ m k es rel, Run (B.served u) (B.tree u) (B.labels u) n = ((Raw.sign m k,es),rel) →
    (SignerLog.sub.exec (B.oracle u i j) .sign (key i j,m)).exit = .success →
    ∃ y, readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign
        (SignerLog.sub.exec (B.oracle u i j) .sign (key i j,m)).state = encode y ∧
      (B.served u).sign es m (PublicRun.visible (B.labels u)
        (fun c => rel c || (B.served u).grant es m c)) = some (encode y)

theorem Draw.signAgreement {Y : Type} (encode : Y → Bytes SignerLog.sub.sizes.signature)
    (cov : footprint (liftM (SignerLog.sub.everyMessageSucceeds (key i j)) :
      OracleComp World Bool) ⊆ D) (keep : B.keep a Q u.val i j)
    (n : ℕ) (sign : IsSign (B.served u) (B.tree u) (B.labels u) n)
    (pack : B.commonPack u i j encode n) :
    ¬ Diff (machinePrograms SignerLog.sub) (key i j) (B.oracle u i j)
      (B.served u) (B.tree u) (B.labels u) (Run (B.served u) (B.tree u) (B.labels u) n) := by
  obtain ⟨m,k,es,rel,eq⟩ := sign
  obtain ⟨success,out⟩ := B.readback a Q u i j cov keep m
  obtain ⟨y,stored,reply⟩ := pack m k es rel eq success
  rw [eq]
  apply response_step
  exact reply.trans ((congrArg some stored.symm).trans out.symm)

#print axioms Draw.readback
#print axioms Draw.signAgreement
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
