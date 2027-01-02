import ReaderLinkConcrete2752
import ReaderLinkSelected2752
import ReaderLinkedLeafRecordSource2752

/-! The concrete link bill on the selected paid records. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel
  (DecodedKernel liftedMemberTab2752 liftedMove2752 tagRow_of_perm obsHead_of_perm
   idle_of_perm rowCount_card_of_perm)
open _root_.Uniform2752.Reader.MenuMaskStable
  (replaceTableSlot columnLaw_of_fiber_shift liftedRoom_of_columnLaw)
open _root_.Uniform2752.Reader.SourceObservation (gridTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
open Short2755.Windows (floorQ)
open LinkReadout
open _root_.Alias29.U2752.Verifier.Leaf (Packet)

open _root_.Alias29.Images
set_option synthInstance.maxSize 35000


def paidLeaf : S.LinkMember → Half → Half → LeafRecords :=
  letI := S.memberTab
  fun u _ _ => ⟨linkedLeafFirst (bank a Q) input u, linkedLeafNode (bank a Q) input u⟩

def paidL := S.linkedL S.paidLeaf

theorem paidL_pop (hi : Q - 2 ≤ 2^127) :
    (∑ ω, ∑ i, ∑ j, ind (S.paidL ω i j)) ≤
    ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
      (6 * ((Q - 6 : ℕ) : ℚ) * floorQ ^ 2) :=
  S.linkedL_pop S.paidLeaf hi

theorem paidL_off (w : S.P.space (Q - 6)) (i j : Half) (no : ¬ S.B.usable w) :
    ¬ S.paidL w i j := S.linkedL_off S.paidLeaf w i j no

variable (u : {w // S.B.usable w}) (i j : Half)

def paidAt := S.linkAt S.paidLeaf u i j

theorem paidAt_fields :
    letI := S.memberTab
    let m := ((S.P.link (Q - 6)).symm u).1
    let r := S.paidAt u i j
    r.first = linkedLeafFirst (bank a Q) input m ∧
    r.node = linkedLeafNode (bank a Q) input m ∧
    r.W = _root_.Alias29.Contest.extend (domain a Q) ∅ (MemberTab.tab m) ∧
    r.pair = _root_.Alias29.U2752.KeygenTie.narrow (S.rows m).signing.pair :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem paidL_iff :
    S.paidL u.val i j ↔ (S.paidAt u i j).Exception (S.readAt u i j) :=
  S.linkedL_iff S.paidLeaf u i j

variable (off : ¬ S.paidL u.val i j)

include off in
theorem paid_leaf_match (p : Packet) (x y : BitVec 256) (v : Fin (2^128))
    (width : _root_.Alias29.U2752.LeafAnswer.width p.layer = 119)
    (selNode : (S.paidAt u i j).node p.layer.val p.tree.toNat (p.leaf % 4096) =
      some (BitVec.ofNat 129 v.val))
    (low : (_root_.Alias29.U2752.LeafAnswer.node p.layer y).toNat % 2^128 = v.val)
    (first : ((S.paidAt u i j).slot p = some p.query ∧ x = (S.paidAt u i j).W p.query) ∨
      ∃ k, S.readAt u i j k p.query x)
    (second : (∃ q, (S.paidAt u i j).slot p = some q ∧
        LinkReadout.step q ((S.paidAt u i j).W q) = some (p.repeatQuery x)) ∨
      ∃ m, S.readAt u i j m (p.repeatQuery x) y) :
    ((S.paidAt u i j).slot p = some p.query ∧ x = (S.paidAt u i j).W p.query) ∨
    ∃ k m, k < m ∧ S.readAt u i j k p.query x ∧ S.readAt u i j m (p.repeatQuery x) y :=
  (S.paidAt u i j).selected_order (read := S.readAt u i j)
    (fun bad => off ((S.paidL_iff u i j).mpr bad)) p x y v width selNode low first second

include off in
theorem paid_key_match (p : Startup.Node × Startup.Node) (x y z : BitVec 256)
    (eq : Pk.pkRootOf p z = Pk.pkRootOf (S.paidAt u i j).pair (S.paidAt u i j).keyC)
    (first : Pk.merge p = Pk.merge (S.paidAt u i j).pair ∨ ∃ k, S.readAt u i j k (Pk.merge p) x)
    (second : Pk.repeatQ 0 x = Pk.repeatQ 0 (S.paidAt u i j).keyA ∨
      ∃ m, S.readAt u i j m (Pk.repeatQ 0 x) y)
    (third : Pk.repeatQ 1 y = Pk.repeatQ 1 (S.paidAt u i j).keyB ∨
      ∃ n, S.readAt u i j n (Pk.repeatQ 1 y) z) :
    p = (S.paidAt u i j).pair ∨ ∃ k m n, k < m ∧ m < n ∧ S.readAt u i j k (Pk.merge p) x ∧
      S.readAt u i j m (Pk.repeatQ 0 x) y ∧ S.readAt u i j n (Pk.repeatQ 1 y) z :=
  (S.paidAt u i j).selected_pair (read := S.readAt u i j)
    (fun bad => off ((S.paidL_iff u i j).mpr bad)) p x y z eq first second third

#print axioms paidL_pop
#print axioms paidL_off
#print axioms paidAt_fields
#print axioms paidL_iff
#print axioms paid_leaf_match
#print axioms paid_key_match
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
