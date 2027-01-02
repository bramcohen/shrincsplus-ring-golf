import ReaderInstalledTrial2752
import Uniform2752NonceKeygen
import SignLogCapIssueKey2752

/-! Generated public keys on all copies. ReaderInstalledProducer2752 §12. -/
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

def actualKey (sk : SecretKey) (H : Hash) : PublicKey :=
  (evalWithAnswerFn H (programs .keygen sk)).getD 0

def rootCells (h : Hash) (p : Node × Node) : Finset Query :=
  let q := merge (KeygenTie.narrow p)
  let r := repeatQ 0 (h q)
  {q,r,repeatQ 1 (h r)}

/-- The three root reads determine their own addresses and the resulting key. -/
theorem rootCells_packet_congr {h g : Hash} {p : Node × Node}
    (agree : ∀ q ∈ rootCells h p, g q = h q) :
    rootCells g p = rootCells h p ∧ packetKey g p = packetKey h p := by
  have first := agree (merge (KeygenTie.narrow p)) (by simp [rootCells])
  have second := agree (repeatQ 0 (h (merge (KeygenTie.narrow p)))) (by simp [rootCells])
  have third := agree (repeatQ 1 (h (repeatQ 0 (h (merge (KeygenTie.narrow p)))))) (by simp [rootCells])
  constructor
  · simp only [rootCells, first, second]
  · change evalWithAnswerFn g (root (KeygenTie.narrow p)) =
      evalWithAnswerFn h (root (KeygenTie.narrow p))
    simp only [root,repeats,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_hQuery,
      first,second,third]

theorem actualPacket {sk : SecretKey} {H h : Hash} {p : Node × Node}
    (top : evalWithAnswerFn H (Top.root Top.scanFull sk) = some p)
    (agree : ∀ q ∈ rootCells h p, H q = h q) : actualKey sk H = packetKey h p := by
  have run : Keygen.Local SignerLog.sub (KeygenTie.budgetOf (KeygenTie.tie sk)) KeygenTie.plan sk :=
    KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk)
  have out := (run.run (KeygenTie.tie_fits sk) H).1
  rw [KeygenTie.model,evalWithAnswerFn_map,top] at out
  have first := agree (merge (KeygenTie.narrow p)) (by simp [rootCells])
  have second := agree (repeatQ 0 (h (merge (KeygenTie.narrow p)))) (by simp [rootCells])
  have third := agree (repeatQ 1 (h (repeatQ 0 (h (merge (KeygenTie.narrow p)))))) (by simp [rootCells])
  simp only [actualKey,programs,machinePrograms,evalWithAnswerFn_map,out]
  change evalWithAnswerFn H (root (KeygenTie.narrow p)) = evalWithAnswerFn h (root (KeygenTie.narrow p))
  simp only [root,repeats,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_hQuery,
    first,second,third]

variable {Ω V C : Type} {D : Finset Query} (a : Adversary size) (Q : ℕ)
    (B : Draw Ω Empty V (Q-6) D)
    (inside : trialSites a Q ⊆ D) (kept : {o // B.usable o} → P → Prop)

def lastTableAt {n : ℕ} (L : Draw Ω Empty V n D) (z : Ω × Half × Half) : Tab D :=
  L.lastTable z.1 z.2.1 z.2.2

def drawKey {n : ℕ} (L : Draw Ω Empty V n D) (z : Ω × Half × Half) : PublicKey :=
  actualKey (key z.2.1 z.2.2) (extend D ∅ (lastTableAt L z))

abbrev actualTrial := trial a Q B inside (drawKey B) kept

theorem actualCommon (base : Ω × Half × Half → C) (hb : Bank.book ⊆ D)
    (calc : ∀ p, C → (DeepDomain D → BitVec 256) → Zeros p)
    (fixed : ∀ y z, base y = base z →
      key y.2.1 y.2.2 = key z.2.1 z.2.2 ∧ B.coins y.1 = B.coins z.1)
    (p : P) (y z : Ω × Half × Half)
    (eq : keptProjection base (lastTableAt B) hb calc p y =
      keptProjection base (lastTableAt B) hb calc p z) :
    (actualTrial a Q B inside kept y).sk = (actualTrial a Q B inside kept z).sk ∧
    (actualTrial a Q B inside kept y).tree = (actualTrial a Q B inside kept z).tree ∧
    (actualTrial a Q B inside kept y).N = (actualTrial a Q B inside kept z).N := by
  obtain ⟨secret,coins⟩ := fixed y z (congrArg Prod.fst eq)
  let r : Fibre C p (lastTableAt B y) (lastTableAt B z) :=
    ⟨hb,deepAtPlace p (calc p),base y,base z,eq⟩
  apply trialCommon a Q B inside (drawKey B) kept y z secret coins
  unfold drawKey actualKey
  rw [secret,r.keygen]

#print axioms rootCells_packet_congr
#print axioms actualPacket
#print axioms actualCommon
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
