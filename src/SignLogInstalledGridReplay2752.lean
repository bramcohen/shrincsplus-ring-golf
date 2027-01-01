import SignLogInstalledGridClock2752

/-! Exact uniform tape splitting and physical replay on a kept placement. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open ShrincsGolf (Adversary Query World)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (footprint machinePrograms calls)
open _root_.Alias29.U2754.Digest (Answer)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open ReaderService Channel
attribute [local irreducible] frame
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 10000
attribute [local irreducible] footprint

/-- Prefix and suffix indices also work for clocks shorter than four. -/
def splitTape (q N : ℕ) (steps : N = q-4) : Tape q ≃ Tape (min 4 q) × Tp N where
  toFun e := (fun i => e ⟨i.val,by omega⟩,
    fun i => BitVec.ofFin (e ⟨i.val+4,by omega⟩))
  invFun z i := if h : i.val < 4 then z.1 ⟨i.val,by omega⟩
    else (z.2 ⟨i.val-4,by omega⟩).toFin
  left_inv e := by
    funext i
    dsimp only
    split
    · rfl
    · exact congrArg e (Fin.ext (by dsimp only; omega))
  right_inv z := by
    apply Prod.ext
    · funext i
      dsimp only
      rw [dif_pos (by omega)]
    · funext i
      dsimp only
      rw [dif_neg (by omega)]
      exact congrArg z.2 (Fin.ext (by dsimp only; omega))

theorem split_suffix (q : ℕ) (z : Tape (min 4 q)) (d : Tp (q-4)) :
    Panel.suffix ((splitTape q (q-4) rfl).symm (z,d)) = d :=
  congrArg Prod.snd ((splitTape q (q-4) rfl).apply_symm_apply (z,d))

variable {Ω K V : Type} {D : Finset Query} (Q : ℕ)
    (B : Draw Ω K V (Q-2-4) D) (a : Adversary SignerLog.sub.sizes)
    (u : {w // B.usable w}) (i j : Half)

/-- The placement coupling and the priced suffix see the same history on
every synchronized step. The endpoint is obtained separately, because
there is no price at the endpoint. -/
theorem Draw.replay_kept (tag : PhysicalTag SignerLog.sub.sizes K)
    (coins : tag.coins = B.coins u.val)
    (kg : evalWithAnswerFn (B.oracle u i j)
      (machinePrograms SignerLog.sub .keygen (key i j)) = some tag.pk)
    (floor : 6 ≤ calls (B.oracle u i j) (machinePrograms SignerLog.sub .keygen (key i j)))
    (low : ∀ m, (SignerLog.sub.exec (B.oracle u i j) .sign (key i j,m)).exit = .success →
      3115009 ≤ calls (B.oracle u i j) (machinePrograms SignerLog.sub .sign (key i j,m)))
    (game : footprint (counted a (key i j)) ⊆ D)
    (honest : footprint (liftM (SignerLog.sub.everyMessageSucceeds (key i j)) :
      OracleComp World Bool) ⊆ D)
    (keep : B.keep a Q u.val i j)
    (tree : B.tree u = tag.tree (machinePrograms SignerLog.sub) a (Q-2))
    (labels : B.labels u = tag.x)
    (z : Tape (min 4 (Q-2))) (g : Game Answer) (r : Starts) (H : DigTab)
    (panel : tag.panel.schemaAt H (opening (config g) r H) = schema (B.layer u)) :
    let pg := machinePrograms SignerLog.sub
    let s := tag.tag pg a (Q-2)
    let d := (splitTape (Q-2) (Q-2-4) rfl).symm (z,B.suffix u)
    let core := (erun (config g) r H (s.player d) (Q-2) (2^40) emptyCore).1
    let o := opening (config g) r H
    let path := real pg (key i j) (B.oracle u i j) (B.served u) (B.tree u)
    let run := Run (B.served u) (B.tree u) (B.labels u)
    Coupled pg (key i j) (B.oracle u i j) (B.served u) (B.tree u) (B.labels u)
        (gridIEP B.layer B.suffix B.tree B.labels B.gate u i j) (Q-2-4) ∧
    ((∀ n ≤ Q-2-4, path n = run n) →
      (run (Q-2-4)).1.1 = .done true ∧
      ∀ t : Fin (Q-2-4),
        revisedExt s.policy s.pg (s.channels d) {core with otherBad := false} (Q-2)
          ⟨4+t.val, by omega⟩ =
          observe (session o tag.panel.back (path t.val).1, (path t.val).2)) := by
  dsimp only
  refine ⟨coupled_gridP B.layer B.suffix B.tree B.labels B.gate
    (machinePrograms SignerLog.sub) B.hd B.hk u i j, ?_⟩
  intro sync
  refine ⟨B.keep_done a Q u i j tag coins kg floor low game honest keep (by omega) tree
    (sync _ le_rfl), ?_⟩
  intro t
  have h := tag.at_suffix (machinePrograms SignerLog.sub) a (Q-2)
    ((splitTape (Q-2) (Q-2-4) rfl).symm (z,B.suffix u)) g r H t
  dsimp only at h
  rw [panel, split_suffix, ← tree, ← labels] at h
  rw [sync t.val t.isLt.le]
  exact h

#print axioms splitTape
#print axioms split_suffix
#print axioms Draw.replay_kept
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
