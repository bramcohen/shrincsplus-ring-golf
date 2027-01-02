import Uniform2752NonceUpperMix
import ReaderInstalledRoot2752
/-! The upper gate fixes all three public-key reads. ReaderInstalledProducer2752 §12. -/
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
open _root_.Alias29.U2752.Coupled (dest_same)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classify_merge classify_repeat)
open Uniform2752.Reader.PlaceLayers (cls clsK)
attribute [local irreducible] classifyQuery
variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query}

structure UpperBasis (C : Type) where
  ref : C → Hash
  key : C → SecretKey
  decode : C → Query → Lab
  release : C → History size → Query → Bool

variable {C : Type} (b : UpperBasis C) (i : C)

structure UpperOrigin (d : Menu V) (h : Hash) : Prop where
  operand : d.operand = b.decode i
  release : d.upperRelease = b.release i
  packet : ∀ q k, cls q = some k →
    d.chainPacket q = UpperWalk.packet (b.key i) (UpperWalk.mix (b.ref i) h) q

theorem upperTransport (hb : Bank.book ⊆ D) (a : Attached d S h sk G)
    (keep : Keeps G D H) (origin : UpperOrigin b i d h) :
    UpperOrigin b i d H := by
  have eq : UpperWalk.packet (b.key i) (UpperWalk.mix (b.ref i) h) =
      UpperWalk.packet (b.key i) (UpperWalk.mix (b.ref i) H) := by
    apply UpperWalk.transfer
    intro q k ck fixed
    have ch : (d.upper h).chain q := by
      change (cls q).isSome = true
      rw [ck]
      rfl
    have m : (Physical.actualUpper d.keep).mem q := .inl ch
    symm
    refine upperRead a keep q (hb (UpperWalk.bank (UpperWalk.step ck)))
      ((Physical.mem_upper _ (d.rawUpper h) q).mpr m) ?_
    rw [UData.Presc,if_pos ch]
    exact ((origin.packet q k ck).trans fixed).symm
  exact ⟨origin.operand,origin.release,fun q k ck =>
    (origin.packet q k ck).trans (congrFun eq q)⟩

theorem upperPair (hb : Bank.book ⊆ D) {p : P} {e : Menu V}
    (left : UpperOrigin b i d h) (right : UpperOrigin b i e H)
    (same : ∀ q ∈ D, Away p q → h q = H q) : UpperMatch d e := by
  intro q ch
  change (cls q).isSome = true at ch
  cases ck : cls q with
  | none => rw [ck] at ch; contradiction
  | some k =>
    rw [left.operand,right.operand,left.release,right.release,left.packet q k ck,
      right.packet q k ck,UpperWalk.mixEq hb (b.ref i) p h H same]

#print axioms upperTransport
#print axioms upperPair
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
