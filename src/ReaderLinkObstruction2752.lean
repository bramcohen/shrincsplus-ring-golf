import ReaderLinkFixed2752

/-! The current direct installation cannot charge these packets on its suffix. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu (Label Answer)
open _root_.Alias29.U2752.Coupled (dest_same)
open _root_.Alias29.U2752.PacketClassifier
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000


open _root_.Alias29.U2754.Images (Bank)
open _root_.Uniform2752.Reader.PlaceLayers (cls clsK)

theorem direct_tree {q : Query} (tree : Physical.treeKind (classifyQuery q)) :
    DirectGate.Direct q := by
  obtain ⟨one,tag⟩ := Physical.class_cell (q := q) (.inr tree)
  refine ⟨one,?_,?_⟩
  · exact tag.elim (fun h => .inr h.1) (fun h => .inl h.1)
  · unfold cls
    cases e : classifyQuery q <;> simp [e, Physical.treeKind,clsK] at tree ⊢

theorem direct_not_free {V : Type} {d : Menu V} {S : Loc → BitVec 256}
    {h : Hash} {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}
    {D : Finset Query} (a : Attached d S h sk G) (hb : Bank.book ⊆ D)
    (fix : DirectGate.Fixed d) {q : Query} (direct : DirectGate.Direct q) :
    q ∉ freeP G.fams G.Δ G.sk := by
  intro free
  have constant (v : BitVec 256) : v = h q := by
    let g : Hash := fun r => if r ∈ freeP G.fams G.Δ G.sk then v else h r
    have agree : ∀ r ∈ D, r ∉ freeP G.fams G.Δ G.sk → g r = h r :=
      fun r _ no => if_neg no
    have eq := DirectGate.read_of_agrees_off_free a hb fix g agree direct
    simpa only [g,if_pos free] using eq
  exact (by decide : (0 : BitVec 256) ≠ 1) ((constant 0).trans (constant 1).symm)

theorem Records.prescribed_tree (R : Records) {q : Query} {v : Answer}
    (hit : R.prescribed q = some v) : Physical.treeKind (classifyQuery q) := by
  unfold Records.prescribed at hit
  cases e : classifyQuery q <;> simp [e,Physical.treeKind] at hit ⊢

#print axioms direct_tree
#print axioms direct_not_free
#print axioms Records.prescribed_tree

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2752 (SignerLog legacy2752)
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
variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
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
    PhysicalTag SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
open Short2755.Windows (floorQ)
open LinkReadout
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.U2752 (LeafAnswer)
open _root_.Alias29.Images
set_option synthInstance.maxSize 35000



open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Run gridServiceP Nfree N0 N1 key)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (past first_ask)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752 (images2752)

variable (u : {w // S.B.usable w}) (i j : Half)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (treeKind)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)


open _root_.Alias29.U2752.PacketClassifier (classify_merge)

theorem tree_not_free {q : Query} (tree : treeKind (classifyQuery q)) :
    ¬ S.linkFree u i j q := by
  letI := S.memberTab
  have att := attachedExpanded (prepare (compiled S.rows Q)) (sites a Q) (Q-6) S.back u i j
  exact direct_not_free att (bank a Q)
    (directFixed S.d (bank a Q) Q (((S.P.link (Q - 6)).symm u).1)) (direct_tree tree)

theorem no_tree_read {k : Fin (Q-6)} {q : Query} {x : BitVec 256}
    (tree : treeKind (classifyQuery q)) (hit : S.readAt u i j k q x) : False := by
  obtain ⟨⟨_,_,_,_,free,_⟩,_⟩ := hit
  exact S.tree_not_free u i j tree free

theorem linkedL_empty (leaf : S.LinkMember → Half → Half → LeafRecords)
    (w : S.P.space (Q-6)) (b c : Half) : ¬ S.linkedL leaf w b c := by
  intro event
  by_cases ok : S.B.usable w
  · let t : {w // S.B.usable w} := ⟨w,ok⟩
    have bad := (S.linkedL_iff leaf t b c).mp event
    rcases bad with ⟨k,q,x,read,hit⟩ | ⟨k,m,p,x,y,z,read,_⟩ | ⟨k,m,n,p,x,y,z,read,_⟩
    · exact S.no_tree_read t b c ((S.linkAt leaf t b c).prescribed_tree hit) read
    · exact S.no_tree_read t b c (q := p.query)
        (by rw [(leaf_input p).1]; trivial) read
    · exact S.no_tree_read t b c (q := Pk.merge p)
        (by rw [classify_merge]; trivial) read
  · exact S.linkedL_off leaf w b c ok event

theorem paidL_empty (w : S.P.space (Q-6)) (b c : Half) : ¬ S.paidL w b c :=
  S.linkedL_empty S.paidLeaf w b c

theorem merge_counterexample :
    ¬ ∀ p, ¬ S.linkFree u i j (Pk.merge p) →
      Pk.merge p = Pk.merge (S.paidAt u i j).pair := by
  intro all
  have every (p : Startup.Node × Startup.Node) : p = (S.paidAt u i j).pair :=
    merge_injective (all p (S.tree_not_free u i j (by rw [classify_merge]; trivial)))
  have eq := (every (0,0)).trans (every (1,0)).symm
  exact (by decide : (0 : BitVec 128) ≠ 1) (congrArg Prod.fst eq)

#print axioms tree_not_free
#print axioms no_tree_read
#print axioms linkedL_empty
#print axioms paidL_empty
#print axioms merge_counterexample
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
