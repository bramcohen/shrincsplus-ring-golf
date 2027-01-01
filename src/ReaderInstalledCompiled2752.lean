import ReaderInstalledRoot2752

/-! Match the compiled row tree to the generated key. ReaderInstalledProducer2752 §12. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)

namespace SignedRow
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

theorem actualDefaultPacket {sk : SecretKey} {H h : Hash} {p : Node × Node}
    (top : (evalWithAnswerFn H (Top.root Top.scanFull sk)).getD (0,0) = p)
    (agree : ∀ q ∈ rootCells h p, H q = h q) : actualKey sk H = packetKey h p := by
  have run : Keygen.Local SignerLog.sub (KeygenTie.budgetOf (KeygenTie.tie sk)) KeygenTie.plan sk :=
    KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk)
  have out := (run.run (KeygenTie.tie_fits sk) H).1
  have input : (evalWithAnswerFn H (KeygenTie.plan.tree sk)).getD KeygenTie.plan.fallback =
      KeygenTie.narrow p := by
    rw [KeygenTie.model,evalWithAnswerFn_map,← top]
    cases evalWithAnswerFn H (Top.root Top.scanFull sk) <;> rfl
  rw [input] at out
  have first := agree (merge (KeygenTie.narrow p)) (by simp [rootCells])
  have second := agree (repeatQ 0 (h (merge (KeygenTie.narrow p)))) (by simp [rootCells])
  have third := agree (repeatQ 1 (h (repeatQ 0 (h (merge (KeygenTie.narrow p)))))) (by simp [rootCells])
  simp only [actualKey,programs,machinePrograms,evalWithAnswerFn_map,out]
  change evalWithAnswerFn H (root (KeygenTie.narrow p)) = evalWithAnswerFn h (root (KeygenTie.narrow p))
  simp only [root,repeats,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_hQuery,
    first,second,third]

def compiled (u : Member F T a D R) : SignedRow V :=
  let r := rows u
  let h := extend D ∅ (MemberTab.tab u)
  let cells := rootCells h r.signing.pair
  {r with
    input := {r.input with
      keep := fun q => r.input.keep q ∨ q ∈ cells
      fixed := fun q => r.input.fixed q ∨ q ∈ cells}
    tree := treeAt a Q (coinAt T a D R u.val) (packetKey h r.signing.pair)}

abbrev installedDraw := draw (compiled rows Q) sites (Q-6) back
abbrev carrier := (plan (compiled rows Q) sites).space (Q-6)

variable (ω : {o // (installedDraw rows Q sites back).usable o}) (i j : Half)

abbrev indexAt := member (compiled rows Q) sites (Q-6) back ω

def retained : P → Prop := (rows (indexAt rows Q sites back ω)).menu.active

def scanAt : Prop :=
  (evalWithAnswerFn (extend D ∅ ((installedDraw rows Q sites back).lastTable ω.val i j))
    (Top.root Top.scanFull (key i j))).getD (0,0) =
    (rows (indexAt rows Q sites back ω)).signing.pair

theorem generated (hb : Bank.book ⊆ D) (top : scanAt rows Q sites back ω i j) :
    let u := indexAt rows Q sites back ω
    drawKey (installedDraw rows Q sites back) (ω.val,i,j) =
      packetKey (extend D ∅ (MemberTab.tab u)) (rows u).signing.pair := by
  let u := indexAt rows Q sites back ω
  let h := extend D ∅ (MemberTab.tab u)
  let B := installedDraw rows Q sites back
  have atRow : Attached (prepare (compiled rows Q) u).menu (rows u).seed h
      (key i j) (B.gate ω i j) :=
    attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω i j
  exact actualDefaultPacket (H := extend D ∅ (B.lastTable ω.val i j)) (sk := key i j)
    (p := (rows u).signing.pair) top (rootRead atRow (lastKeeps B ω i j) hb _
      (fun _ m => ⟨.inr m,.inr m⟩))

variable (inside : trialSites a Q ⊆ D)

abbrev runTrial := actualTrial a Q (installedDraw rows Q sites back) inside
  (retained rows Q sites back)

theorem grid (hb : Bank.book ⊆ D) (top : scanAt rows Q sites back ω i j) :
    OnDraw (runTrial rows Q sites back inside (ω.val,i,j))
      (installedDraw rows Q sites back) ω i j := by
  let B := installedDraw rows Q sites back
  let u := indexAt rows Q sites back ω
  apply onDraw a Q B inside (drawKey B) (retained rows Q sites back) (ω.val,i,j) ω.property
  · rw [generated rows Q sites back ω i j hb top]
    rfl
  · exact ⟨u.val.2.2.2.1.1,rfl⟩

theorem runMatch (hb : Bank.book ⊆ D) (top : scanAt rows Q sites back ω i j)
    (salts : ∀ m, saltQuery (key i j) m ∈ D) (messages : ∀ r m, msg r m ∈ D) :
    let u := indexAt rows Q sites back ω
    (rows u).signing.Match (compiled rows Q u).menu (extend D ∅ (MemberTab.tab u))
      (runTrial rows Q sites back inside (ω.val,i,j)) (installedDraw rows Q sites back)
      ω i j (rows u).seed :=
  signingMatch (compiled rows Q) sites (Q-6) back ω i j
    (grid rows Q sites back ω i j inside hb top) salts messages
    (trialKept a Q (installedDraw rows Q sites back) inside (drawKey (installedDraw rows Q sites back)) (retained rows Q sites back)
      (ω.val,i,j) ω.property)

#print axioms actualDefaultPacket
#print axioms generated
#print axioms grid
#print axioms runMatch
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
