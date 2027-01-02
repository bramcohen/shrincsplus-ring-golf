import SignLogInstalledGridPath2752
import Uniform2752ReaderClock
import Uniform2754TransportBottomDriverUnderExact
import Uniform2754TransportBottomDriverTerminal

/-! Clock the actual retained win on the padded suffix tree. The sign cost
is needed only on successful runs, furnished here by Draw.readback. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.U2752
open _root_.Alias29.Contest (Programs footprint machinePrograms calls count)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.ReaderService (reads pad)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key Run)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 30000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] footprint

section Clock
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (sk : SecretKey)
    (j : Query) (a : ℕ)

private theorem idle (t : Raw sz Bool) :
    (Raw.eval h pg sk (reads j t a)).1 = (Raw.eval h pg sk t).1 ∧
    (Raw.eval h pg sk (reads j t a)).2.2.length =
      a + (Raw.eval h pg sk t).2.2.length := by
  induction a with
  | zero => simp only [reads, Nat.zero_add, and_self]
  | succ a ih =>
    simp only [reads, Raw.eval, List.length_cons, ih.1, ih.2, Nat.succ_add, and_self]

theorem pad_paid (t : Raw sz Bool)
    (low : ∀ m, a + 1 ≤ calls h (pg .sign (sk,m))) :
    (Raw.eval h pg sk (pad j a t)).1 = (Raw.eval h pg sk t).1 ∧
    (Raw.eval h pg sk (pad j a t)).2.2.length ≤ (Raw.eval h pg sk t).2.1 := by
  induction t with
  | done => simp [pad, Raw.eval]
  | ask q k ih =>
    obtain ⟨e,n⟩ := ih (h q)
    simp only [pad, Raw.eval, List.length_cons]
    exact ⟨e, by omega⟩
  | sign m k ih =>
    obtain ⟨e,n⟩ := ih (evalWithAnswerFn h (pg .sign (sk,m)))
    rw [pad]
    obtain ⟨b,l⟩ := idle pg h sk j a (.sign m (fun v => pad j a (k v)))
    rw [b,l]
    simp only [Raw.eval, List.length_cons]
    have := low m
    exact ⟨e, by omega⟩

private theorem same_after (adv : Adversary sz) :
    InstallGame.after pg adv sk = Uniform2754.Compiler.after pg sk adv := by
  rfl

theorem clock_terminal {K E : Type} (tag : PhysicalTag sz K)
    (adv : Adversary sz) (Q : ℕ) (p : Service sz E)
    (kg : evalWithAnswerFn h (pg .keygen sk) = some tag.pk)
    (floor : 6 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 3115009 ≤ calls h (pg .sign (sk,m)))
    (win : InstallGame.wins Q
      (execute h tag.coins (count (InstallGame.after pg adv sk) 0) 0)) :
    let t := tag.tree pg adv (Q-2)
    (real pg sk h p t (Q-6)).1 = (.done true,(Raw.eval h pg sk t).2.2.reverse) := by
  rw [same_after pg sk adv] at win
  have eq := under_exact pg h tag.coins sk adv tag.pk Q kg (by omega)
    (fun m => Nat.le_trans (by decide) (low m)) win
  rw [← eq, compile_eq pg h tag.coins sk _ tag.pk kg] at win
  dsimp only [InstallGame.wins] at win
  obtain ⟨ok,cost⟩ := win
  obtain ⟨e,n⟩ := pad_paid pg h sk Uniform2754.Compiler.Tape.ReaderService.padding
    3115008 (compile pg (underCap adv (Q-2)) tag.coins tag.pk) low
  have enough : (Raw.eval h pg sk (tag.tree pg adv (Q-2))).2.2.length ≤ Q-6 :=
    Nat.le_trans n (by omega)
  dsimp only [real]
  rw [walk_done pg sk h p _ [] (fun _ => false) (Q-6) enough, List.append_nil]
  have yes : (Raw.eval h pg sk (tag.tree pg adv (Q-2))).1 = true := e.trans ok
  rw [yes]
end Clock

variable {Ω K V E : Type} {N : ℕ} {D : Finset Query}
    (B : Draw Ω K V N D) (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (u : {w // B.usable w}) (i j : Half)

theorem Draw.keep_terminal (tag : PhysicalTag SignerLog.sub.sizes K)
    (p : Service SignerLog.sub.sizes E)
    (coins : tag.coins = B.coins u.val)
    (kg : evalWithAnswerFn (B.oracle u i j)
      (machinePrograms SignerLog.sub .keygen (key i j)) = some tag.pk)
    (floor : 6 ≤ calls (B.oracle u i j) (machinePrograms SignerLog.sub .keygen (key i j)))
    (low : ∀ m, (SignerLog.sub.exec (B.oracle u i j) .sign (key i j,m)).exit = .success →
      3115009 ≤ calls (B.oracle u i j) (machinePrograms SignerLog.sub .sign (key i j,m)))
    (game : footprint (counted a (key i j)) ⊆ D)
    (honest : footprint (liftM (SignerLog.sub.everyMessageSucceeds (key i j)) :
      OracleComp World Bool) ⊆ D)
    (keep : B.keep a Q u.val i j) :
    let t := tag.tree (machinePrograms SignerLog.sub) a (Q-2)
    (real (machinePrograms SignerLog.sub) (key i j) (B.oracle u i j) p t (Q-6)).1 =
      (.done true,(Raw.eval (B.oracle u i j) (machinePrograms SignerLog.sub)
        (key i j) t).2.2.reverse) := by
  apply clock_terminal _ _ _ tag a Q p kg floor
    (fun m => low m (B.readback a Q u i j honest keep m).1)
  rw [coins]
  exact ((B.keep_usable a Q u i j game).mp keep).2

/-- The synchronized terminal used at the signal step. No uniformity of
the tag's public key over unrelated columns is assumed. -/
theorem Draw.keep_done (tag : PhysicalTag SignerLog.sub.sizes K)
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
    (steps : N = Q-6)
    (tree : B.tree u = tag.tree (machinePrograms SignerLog.sub) a (Q-2))
    (sync : real (machinePrograms SignerLog.sub) (key i j) (B.oracle u i j)
        (B.served u) (B.tree u) N = Run (B.served u) (B.tree u) (B.labels u) N) :
    (Run (B.served u) (B.tree u) (B.labels u) N).1.1 = .done true := by
  have term := B.keep_terminal a Q u i j tag (B.served u) coins kg floor low game honest keep
  dsimp only at term
  rw [← tree, ← steps] at term
  rw [← sync]
  exact congrArg Prod.fst term

#print axioms Draw.keep_done
#print axioms pad_paid
#print axioms clock_terminal
#print axioms Draw.keep_terminal
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
