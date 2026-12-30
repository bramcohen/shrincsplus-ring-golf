import Uniform2752NonceTopTrace

/-! Classify both kinds of top scan queries as unclassified upper tree packets. See NonceCount2752.md. -/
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

open _root_.Alias29.U2754.Images
open _root_.Alias29.Images.FieldTree (coefsM grpCalls nGrps wirePrfHt seqM)
open _root_.Alias29.Images.Tree (seed128 htN)
open _root_.Alias29.Contest (hQuery)
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program (queryList_cons queryList_bind)
open Uniform2752.CountScreen (layer)
attribute [local irreducible] Bank.book allTrees total
namespace TopReplay

open _root_.Alias29.U2752.PacketClassifier (classifyQuery classifyWords classify_mk)
open _root_.Alias29.Images.FieldTree (wireCircuit TAG_CIRCUIT hiMaskOf)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Uniform2752.KeyTreeSep (QAll)
attribute [local semireducible] QAll

def TreeCall (q : Query) := Physical.treeKind (classifyQuery q) ∧ cls q = none

theorem treeHeader (w v : ℕ) (tag : w % 256 = 0) (lev : w / 4096 % 16 = 3)
    (kind : w / 256 % 16 = 1 ∨ w / 256 % 16 = 2) :
    Physical.treeKind (classifyWords w v) ∧ clsK (classifyWords w v) = none := by
  rcases kind with hk|hk <;> simp [classifyWords,tag,lev,hk] <;>
    split_ifs <;> exact ⟨trivial,rfl⟩

theorem treeMk (w : ℕ → BitVec 64) (tag : (w 0).toNat % 256 = 0)
    (lev : (w 0).toNat / 4096 % 16 = 3)
    (kind : (w 0).toNat / 256 % 16 = 1 ∨ (w 0).toNat / 256 % 16 = 2) :
    TreeCall (mkQuery 1 (by decide) w) := by
  have ne : (w 0).toNat ≠ 3 := by omega
  unfold TreeCall cls
  rw [classify_mk w ne]
  exact treeHeader _ _ tag lev kind

theorem treeCircuit (k w j i st : ℕ) (ns : List Node) (kind : k = 1 ∨ k = 2) :
    TreeCall (wireCircuit 1 (by decide) k 3 w j i st ns) := by
  obtain ⟨tag,hk,lev,_⟩ := Top.packHdr0_fields TAG_CIRCUIT k 3 j i st (hiMaskOf ns)
  unfold wireCircuit
  apply treeMk <;> simp only [if_true]
  · exact tag
  · exact lev
  · rw [hk]
    omega

theorem scanTags : Top.ScanQueries TreeCall :=
  ⟨fun _ _ _ => treeCircuit 1 _ _ _ _ _ (.inl rfl),
   fun _ _ _ => treeCircuit 2 _ _ _ _ _ (.inr rfl)⟩

theorem treeList {α : Type} (f : OracleComp HashSpec α) (h : Hash)
    (ok : QAll TreeCall f) : ∀ q ∈ queryList h f, TreeCall q := by
  induction f using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    change TreeCall q ∧ ∀ x, QAll TreeCall (k x) at ok
    rw [queryList_cons]
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ok.1
    · exact ih (h q) (ok.2 _) r hr

#print axioms treeHeader
#print axioms treeMk
#print axioms treeCircuit
#print axioms scanTags
#print axioms treeList


end TopReplay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
