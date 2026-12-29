import Uniform2752ReaderObservedSlots
import Uniform2752ReaderLogBoard

/-! At an active prepared tag the scan depends only on the carry.
Use that identity at the exact slot family of the routed reader. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Digest (Answer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf (Query Hash SecretKey)

open Strong2754.Fresh Strong2754.Fresh.BranchDraw
open _root_.Uniform2752.Machine (Replica)
open _root_.Uniform2752.Machine.Completion (onePair jointSample)
open RoutedLeaf

variable {K Z I J : Type} [Fintype Z] [DecidableEq K]
    (leaf : Leaves K Z) (F : K → Failures) (carry : Z → Carry point2752)
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)

abbrev scanAt (z : Z) := quietScan (carry z)
abbrev routedTags := readerTags leaf F (scanAt carry)
abbrev routedDecoder := leafDecoder leaf F (scanAt carry)

variable (P : (routedTags leaf F carry).B → PreparedLeaf)
    (agree : ∀ b, (P b).carry = carry b.val.1)

def serviceSlots (b : (routedTags leaf F carry).B) :=
  slots (routedTags leaf F carry) a Q
    (assigned (routedTags leaf F carry) (fun t => (P t).routed)) b

include agree in
theorem service_scan (b t : (routedTags leaf F carry).B) :
    (serviceSlots leaf F carry a Q P b (some t)).input = scanAt carry t.val.1 :=
  congrArg quietScan (agree t)

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (loc : ∀ i j, L (i,j) → Z)
    (r : ∀ z, Replica (SF (routedDecoder leaf F carry z)))
    (s : ∀ t, Replica (BranchDraw.law leaf (fun k => usable (F k)) (routedDecoder leaf F carry) t))
    (freq : ∀ z, Pr[= z | jointSample L loc] = ENNReal.ofReal (leaf.p z : ℝ))
    (C : (I × Uniform2754.Compiler.Tape (Q-2)) × J → Type) [∀ z, Fintype (C z)]
    (index : ∀ i d j, C ((i,d),j) ≃
      Population leaf (fun k => usable (F k)) (routedDecoder leaf F carry) L r s (i,j))

include freq agree in
theorem service_joint (k : K) (b : (routedTags leaf F carry).B) (v : ReaderAtom (Q-2)) :
    let T := routedTags leaf F carry
    let ok := fun k => usable (F k)
    let dec := routedDecoder leaf F carry
    let pop := Population leaf ok dec L r s
    let obs := BranchDraw.observation leaf ok dec L loc r s
    let z := serviceSlots leaf F carry a Q P b
    castQ (onePair C (fun e j c =>
      leaf.key (loc e.1 j (index e.1 e.2 j c).1.1) = k ∧
      selectedTag leaf ok dec pop obs C index e j c = some b ∧
      selectedAtom leaf ok dec pop obs C index e j c = v)) ≤
      castQ (if T.tagKey b = k then T.w b else 0) *
        Pr[= v | atomLaw (Q-2) (gameAt F T Q z (live_usable leaf F (scanAt carry)) b)
          (optionsAt F T Q z b)] :=
  slot_joint leaf F (scanAt carry) Q (serviceSlots leaf F carry a Q P b)
    (service_scan leaf F carry a Q P agree b) L loc r s freq C index k b v

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
