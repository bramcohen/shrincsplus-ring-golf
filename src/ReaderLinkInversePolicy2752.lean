import ReaderLinkInverseLaunch2752
import ReaderLinkMixedInstalled2752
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
open Exposure
open _root_.Alias29.U2752.Verifier.Leaf (Packet)

open _root_.Alias29.Images
set_option synthInstance.maxSize 35000



open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Run gridServiceP Nfree N0 N1 key)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (past first_ask)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752 (images2752)

variable (w : {w // S.B.usable w}) (i j : Half)


open _root_.Alias29.Contest (extend)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (programs)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (OnDraw scopeWalk)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (first_ask)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (rawScope)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (treeKind)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)


open PoolReadout (secret)



open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidHit)
open _root_.Uniform2752.Reuse.Mask.LogRows (Tri Opp Cylinders)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.Digest (Place)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.Shortage (Ans)


open _root_.Uniform2752.Reader.PlaceLayers (cls treesL)
open _root_.Uniform2752.Reuse.Mask.LogRows (tau)
open _root_.Uniform2752.Reader.PM


open _root_.Uniform2752.Reader.PaidCylinder (paidLeafFirst paidLeafNode)
open _root_.Alias29.U2752.PacketClassifier (classify_merge classify_repeat)

def inverseRecords : Records :=
  ⟨extend (domain a Q) ∅ (S.inverseAt w i j),
    paidLeafFirst (bank a Q) input (S.inverseAt w i j),
    paidLeafNode (bank a Q) input (S.inverseAt w i j),
    (S.paidAt w i j).pair⟩

theorem inverse_word {q : Query} (dir : DirectGate.Direct q) :
    (S.inverseRecords w i j).W q = (S.paidAt w i j).W q := by
  have mem : q ∈ domain a Q := bank a Q (_root_.Alias29.U2754.Images.Bank.included dir.1)
  have e := S.word_at_cell w i j ⟨q,mem⟩
  change extend (domain a Q) ∅ (S.inverseAt w i j) q = _
  simp only [extend,dif_pos mem]
  refine Eq.trans ?_ e.symm
  exact Inverse.at_direct (bank a Q) (PoolReadout.raw (S.readout.index (w.val,i,j)).1)
    (S.linkHash w i j) (S.tableAt w) ⟨q,mem⟩ dir

theorem inverse_keys :
    (S.inverseRecords w i j).keyA = (S.paidAt w i j).keyA ∧
    (S.inverseRecords w i j).keyB = (S.paidAt w i j).keyB ∧
    (S.inverseRecords w i j).keyC = (S.paidAt w i j).keyC := by
  have a₀ : (S.inverseRecords w i j).keyA = (S.paidAt w i j).keyA := by
    unfold Records.keyA
    exact S.inverse_word w i j (direct_tree (by rw [classify_merge]; trivial))
  have b₀ : (S.inverseRecords w i j).keyB = (S.paidAt w i j).keyB := by
    unfold Records.keyB
    rw [a₀]
    exact S.inverse_word w i j (direct_tree (by rw [(classify_repeat _).1]; trivial))
  refine ⟨a₀,b₀,?_⟩
  unfold Records.keyC
  rw [b₀]
  exact S.inverse_word w i j (direct_tree (by rw [(classify_repeat _).2]; trivial))

theorem inverse_draw_key :
    drawKey S.B (w.val,i,j) =
      Pk.pkRootOf (S.inverseRecords w i j).pair (S.inverseRecords w i j).keyC := by
  rw [(S.inverse_keys w i j).2.2]
  exact S.paid_draw_key w i j

theorem inverse_info :
    letI := S.memberTab
    canonical (fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j)) =
      (S.inverseRecords w i j).info := by
  letI := S.memberTab
  refine (S.paid_info w i j).trans ?_
  unfold Records.info
  rw [(S.inverse_keys w i j).1,(S.inverse_keys w i j).2.1]
  rfl

def inverseL (z : S.P.space (Q-6)) (k l : Half) :=
  letI := S.memberTab
  shared (Q := Q) (Y := S.B) S.readout S.exteriorService S.inverseRecords (z,k,l)

theorem inverseL_pop (hi : Q-2 ≤ 2^127) :
    (∑ z, ∑ k, ∑ l, ind (S.inverseL z k l)) ≤
      ((Fintype.card (S.P.space (Q-6)) : ℚ) * (2^128 * 2^128)) *
        (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2) := by
  letI := S.memberTab
  exact shared_population (Q := Q) (Y := S.B) S.readout S.exteriorService
    S.inverseRecords (by omega)

#print axioms inverse_word
#print axioms inverse_keys
#print axioms inverse_draw_key
#print axioms inverse_info
#print axioms inverseL_pop
theorem inverse_key (w : {w // S.B.usable w}) (i j : Half)
    (off : ¬ S.inverseL w.val i j) (p : Startup.Node × Startup.Node)
    (x y z : BitVec 256) (eq : Pk.pkRootOf p z = drawKey S.B (w.val,i,j))
    (first : Pk.merge p = Pk.merge (S.inverseRecords w i j).pair ∨
      ∃ k, S.exteriorRead w.val i j k (Pk.merge p) x)
    (second : Pk.repeatQ 0 x = Pk.repeatQ 0 (S.inverseRecords w i j).keyA ∨
      ∃ l, S.exteriorRead w.val i j l (Pk.repeatQ 0 x) y)
    (third : Pk.repeatQ 1 y = Pk.repeatQ 1 (S.inverseRecords w i j).keyB ∨
      ∃ m, S.exteriorRead w.val i j m (Pk.repeatQ 1 y) z) :
    p = (S.inverseRecords w i j).pair ∨ ∃ k l m, k < l ∧ l < m ∧
      S.exteriorRead w.val i j k (Pk.merge p) x ∧
      S.exteriorRead w.val i j l (Pk.repeatQ 0 x) y ∧
      S.exteriorRead w.val i j m (Pk.repeatQ 1 y) z := by
  letI := S.memberTab
  exact mixed_order (Q := Q) (Y := S.B) S.readout S.exteriorService S.inverseRecords
    S.inverse_draw_key S.inverse_info w i j off p x y z eq first second third

#print axioms inverse_key
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
