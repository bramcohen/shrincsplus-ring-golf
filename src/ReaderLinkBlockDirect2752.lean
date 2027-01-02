import ReaderLinkDirectWord2752
import ReaderLinkBlockWitness2752
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.Images
open ShrincsGolfCandidate.S2795.Wire


namespace AtomStep
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.Digest (Place)
open _root_.Alias29.U2752.LogHeap.Logical (Inputs)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (load read_query six_answer repeat_header)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame msg frame_eq)


open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open _root_.Alias29.Images.FieldTree (hiMaskOf)

open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidHit)
open _root_.Uniform2752.Reuse.Mask.LogRows (Tri Opp taggedInputs)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.Shortage (Ans)

variable {D : Finset Query} {p : Place} {l : Layer}
    {t : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    {j : PaidCell D p l} {v : Ans}


open _root_.Uniform2752.Reader.PlaceLayers (cls clsK)

theorem join_direct {q : Query} (one : q.1 = 0) {m : ℕ}
    (low : w0 q % 65536 = 4096 * m + 512) : DirectGate.Direct q := by
  unfold w0 at low
  have tag : (unpackWord q.2 0).toNat % 256 = 0 := by omega
  have kind : (unpackWord q.2 0).toNat / 256 % 16 = 2 := by omega
  refine ⟨one,.inr ?_,?_⟩
  · rw [Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.word_zero] at tag
    omega
  · unfold cls classifyQuery
    simp only [one,ne_eq,not_true_eq_false,if_false]
    split
    · rfl
    · simp only [classifyWords,tag,kind]
      split_ifs <;> rfl

theorem occupied_direct (record : paidHit p l t c r b) (reply : r j = some v) :
    DirectGate.Direct j.val.val := by
  obtain ⟨_,one,_⟩ := record.reply_paidRow reply
  rcases record.tip_record reply with low | offer | ⟨f,n,k,x,hk,_,same | again⟩
  · exact join_direct one low
  · exact DirectGate.offer one offer
  · apply direct_tree
    rw [same,hk,(first_fields _ _ _ _ _).1]
    trivial
  · apply direct_tree
    rw [again,(again_fields _ _ _ _ _ _).1]
    trivial

#print axioms join_direct
#print axioms occupied_direct
end AtomStep
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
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



theorem direct_word {q : Query} (dir : DirectGate.Direct q) :
    S.linkHash w i j q = (S.paidAt w i j).W q := by
  letI := S.memberTab
  have att := attachedExpanded (prepare (compiled S.rows Q)) (sites a Q) (Q-6) S.back w i j
  have fix := directFixed S.d (bank a Q) Q (((S.P.link (Q - 6)).symm w).1)
  have outside : ¬ S.linkFree w i j q := direct_not_free att (bank a Q) fix dir
  have word := DirectGate.read (H := (S.B.gate w i j).T) att (fun _ _ _ => rfl)
    (bank a Q) fix dir
  exact (congrFun (Expanded.oracle_eq S.P S.back w i j) q).trans
    ((unchanged (S.B.gate w i j) (S.B.tree w) (S.B.labels w) (S.B.suffix w) outside).trans word)

theorem direct_visible_word (v : {v // S.B.usable v}) (k l : Half)
    (eq : fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j) =
      fullFrame (Q := Q) (Y := S.B) S.readout (v.val,k,l))
    {q : Query} (dir : DirectGate.Direct q)
    (signed : treeKind (classifyQuery q) → S.signerAt w i j q) :
    (S.paidAt w i j).W q = (S.paidAt v k l).W q := by
  letI := S.memberTab
  by_cases tree : treeKind (classifyQuery q)
  · exact S.direct_signed_word w i j v k l eq tree (signed tree)
  have mem : q ∈ domain a Q := bank a Q (_root_.Alias29.U2754.Images.Bank.included dir.1)
  have h := frame_visible (Q := Q) (Y := S.B) S.readout (w.val,i,j) (v.val,k,l) eq
    ⟨q,mem⟩ (fun hu => tree (mem_filter.mp hu).2.2)
  have act : S.linkHash w i j q = S.linkHash v k l q := by
    simp only [lastTableAt,Draw.lastTable,dif_pos w.property,dif_pos v.property] at h
    exact h
  exact (S.direct_word w i j dir).symm.trans (act.trans (S.direct_word v k l dir))

open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidHit)
open _root_.Uniform2752.Reuse.Mask.LogRows (Tri Opp Cylinders)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.Digest (Place)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.Shortage (Ans)

def tableAt : (domain a Q) → Ans :=
  letI := S.memberTab
  MemberTab.tab (((S.P.link (Q - 6)).symm w).1)

theorem word_at_cell (q : domain a Q) : (S.paidAt w i j).W q.val = S.tableAt w q := by
  letI := S.memberTab
  rw [(S.paidAt_fields w i j).2.2.1]
  simp only [extend,dif_pos q.property]
  rfl

theorem block_matched (v : {v // S.B.usable v}) (k l : Half)
    (eq : fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j) =
      fullFrame (Q := Q) (Y := S.B) S.readout (v.val,k,l))
    {p : Place} {L : Layer} {t : Tri (layerNumber L).val}
    {c : Fin (newCT (layerNumber L).succ.val)}
    {r : PaidCell (domain a Q) p L → Option Ans} {b : Opp (layerNumber L).val}
    (record : paidHit p L t c r b)
    (matched : Cylinders.matchesBlock r (fun u => S.tableAt w u.val))
    (signed : ∀ u x, r u = some x → treeKind (classifyQuery u.val.val) →
      S.signerAt w i j u.val.val) :
    Cylinders.matchesBlock r (fun u => S.tableAt v u.val) := by
  intro u x hit
  have same := S.direct_visible_word w i j v k l eq
    (AtomStep.occupied_direct record hit) (signed u x hit)
  rw [S.word_at_cell w i j u.val,S.word_at_cell v k l u.val] at same
  exact same.symm.trans (matched u x hit)

#print axioms word_at_cell
#print axioms block_matched
#print axioms direct_word
#print axioms direct_visible_word
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
