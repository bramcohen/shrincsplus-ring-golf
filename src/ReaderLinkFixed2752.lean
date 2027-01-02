import ReaderLinkObserved2752

/-! Retained tree requests outside the free set. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu (Label)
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

theorem tree_not_chain (k : PacketKind) (tree : Physical.treeKind k) :
    ¬ Physical.chainKind k := by
  cases k <;> simp [Physical.treeKind,Physical.chainKind] at *

theorem fixed_tree {V : Type} {d : Menu V} {S : Loc → BitVec 256}
    {h : Hash} {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}
    (a : Attached d S h sk G) {q : Query}
    (keep : d.keep q) (tree : Physical.treeKind (classifyQuery q))
    (outside : q ∉ Nfree (N0 G.Δ (N1 G.fams)) G.sk) :
    d.fixed q ∧ G.T q = h q := by
  have mem : q ∈ (d.upper h).cells :=
    (Physical.mem_upper (Physical.actualUpper d.keep) (d.rawUpper h) q).2
      (.inr ⟨keep,.inl tree⟩)
  have shape := Physical.upper_shape (Physical.actualUpper d.keep) (d.rawUpper h) q mem
  have ng : ¬ Gen G.sk q := not_gen_of_form (shape_disj G.Δ shape).2
  have nc : ¬ (d.upper h).chain q := fun ch =>
    tree_not_chain _ tree (Physical.parsedK (classifyQuery q) ch)
  have dc : (d.four S h 3).decode q = some ⟨q,mem⟩ := by
    change (@dite _ (q ∈ (d.upper h).cells) (Classical.propDecidable _)
      (fun h => some ⟨q,h⟩) (fun _ => none)) = some ⟨q,mem⟩
    exact dif_pos mem
  have pick := gateAt_of_decode (d.four S h) (d.disjoint S h)
    (k := 3) (c := ⟨q,mem⟩) (q := q) dc
  have presc : (d.upper h).Presc q := by
    by_contra np
    apply outside
    rw [a.families]
    exact mem_filter.mpr ⟨mem_union_right _ ((mem_N1 _).2 ⟨_,pick,np⟩),ng⟩
  have tw := G.place.2.1
  change TableWord G.fams G.T at tw
  rw [a.families] at tw
  refine ⟨?_,tw q _ pick presc⟩
  rw [UData.Presc,if_neg nc] at presc
  exact presc

theorem unchanged {sz : Sizes} {K V : Type} {N : ℕ}
    (G : ReaderGateP sz K V) (t : Raw sz Bool) (x : K × Coord → Label)
    (d : Tp N) {q : Query} (outside : q ∉ Nfree (N0 G.Δ (N1 G.fams)) G.sk) :
    destS (schema G.Δ) (N0 G.Δ (N1 G.fams)) t x G.sk G.T d q = G.T q := by
  let A := sched (n := N) (schema G.Δ).service (N0 G.Δ (N1 G.fams)) t x G.sk
    (uses_schema (schema G.Δ))
  exact dest_same A G.T d (q := q) (fun i hit => outside (A.inN d i q hit))

#print axioms tree_not_chain
#print axioms fixed_tree
#print axioms unchanged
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

def paidMenu :=
  letI := S.memberTab
  (prepare (compiled S.rows Q) (((S.P.link (Q - 6)).symm u).1)).menu

theorem retained_fixed {q : Query} (keep : (S.paidMenu u).keep q)
    (tree : treeKind (classifyQuery q)) (outside : ¬ S.linkFree u i j q) :
    (S.paidMenu u).fixed q ∧ S.linkHash u i j q = (S.paidAt u i j).W q := by
  letI := S.memberTab
  have att := attachedExpanded (prepare (compiled S.rows Q)) (sites a Q) (Q-6) S.back u i j
  have h := fixed_tree att keep tree outside
  refine ⟨h.1,?_⟩
  exact (congrFun (Expanded.oracle_eq S.P S.back u i j) q).trans
    ((unchanged (S.B.gate u i j) (S.B.tree u) (S.B.labels u) (S.B.suffix u) outside).trans h.2)

#print axioms retained_fixed
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
