import Uniform2752NonceLiveSource
import ReaderPhysicalRequests2752

/-! Membership survives painting. See NonceCount2752.md. -/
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


open Uniform2754.Calls.Wire (Ring widen)
open Physical (packed)

open Physical (Slot nextSlot child Examined kind middleData)
open Supplier (Cache Var)
variable {m : Menu Var} {c : Cache} {r : Ring}

theorem paintVisit (h : Hash) (first : kind m.active r = .unary ∨ kind m.active r = .half)
    (hit : (m.visits.data m.active).Presc r) : MiddleVisit m h r := by
  obtain ⟨x,hx,mx⟩ := hit
  exact ⟨first,paint h (m.visits.data m.active) r x,List.mem_map.mpr ⟨x,hx,rfl⟩,mx⟩

theorem unaryVisit (h : Hash) (vis : m.visits = c.examined)
    (tag : kind m.active r = .unary)
    (i : c.Idx (nextSlot r)) (hi : i ∈ c.unary (nextSlot r)) (arg : i.val = r.x) :
    MiddleVisit m h r := by
  apply paintVisit h (Or.inl tag)
  rw [vis]
  let s := nextSlot r
  let w := c.readOne s i.val
  have mem : (i,w) ∈ c.examined.one s := List.mem_map.mpr ⟨i,hi,rfl⟩
  refine ⟨([c.source s i],w),?_,?_⟩
  · have one : ([c.source s i],w) ∈ c.examined.singles s :=
      List.mem_map.mpr ⟨(i,w),mem,rfl⟩
    simpa only [Examined.data,middleData,Examined.raw,tag] using one
  · change [(c.examined.data m.active).srcVal (c.source s i)] = _
    rw [Examined.value]
    have op : (c.examined.data m.active).ops r = [r.x] := by
      simp only [MData.ops,Examined.data,middleData,tag]
    rw [op]
    exact congrArg (fun x => [x]) ((c.source_eq s i).trans arg)

theorem pairVisit (h : Hash) (vis : m.visits = c.examined)
    (tag : kind m.active r = .half)
    (i : c.Idx (child r false)) (j : c.Idx (child r true))
    (yes : (c.selected (child r false)).isSome ∧ (c.selected (child r true)).isSome)
    (both : (i,j) ∈ c.binary (child r false) (child r true))
    (left : i.val = r.x) (right : j.val = r.y) : MiddleVisit m h r := by
  apply paintVisit h (Or.inr tag)
  rw [vis]
  let s := child r false
  let t := child r true
  let w := c.readPair s t i.val j.val
  have mem : (i,j,w) ∈ c.pair s t := by
    rw [Cache.pair,if_pos yes]
    exact List.mem_map.mpr ⟨(i,j),both,rfl⟩
  refine ⟨([c.source s i,c.source t j],w),?_,?_⟩
  · have pair : ([c.source s i,c.source t j],w) ∈ c.examined.pairs s t :=
      List.mem_map.mpr ⟨(i,j,w),mem,rfl⟩
    simpa only [Examined.data,middleData,Examined.raw,tag] using pair
  · change [(c.examined.data m.active).srcVal (c.source s i),
      (c.examined.data m.active).srcVal (c.source t j)] = _
    rw [Examined.value,Examined.value]
    have op : (c.examined.data m.active).ops r = [r.x,r.y] := by
      simp only [MData.ops,Examined.data,middleData,tag]
    rw [op]
    change [Physical.sourceLabel c.value (c.source s i),
      Physical.sourceLabel c.value (c.source t j)] = _
    rw [c.source_eq,c.source_eq,left,right]

#print axioms paintVisit
#print axioms unaryVisit
#print axioms pairVisit

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
