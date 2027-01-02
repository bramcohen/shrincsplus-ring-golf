import ReaderLinkPaid2752
import ReaderFirstOccurrence2752

/-! Link witnesses from the release history and the installed key. -/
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



open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Run gridServiceP Nfree N0 N1 key)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (past first_ask)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752 (images2752)

variable (u : {w // S.B.usable w}) (i j : Half)

abbrev linkService := gridServiceP S.B.layer S.B.suffix u
abbrev linkHash := S.B.oracle u i j

def linkFree (q : Query) :=
  let g := S.B.gate u i j
  q ∈ Nfree (N0 g.Δ (N1 g.fams)) g.sk

def linkSeen (q : Query) :=
  Event.read q (S.linkHash u i j q) ∈
    past (S.linkService u) (S.B.tree u) (S.B.labels u) (Q - 6)

def linkReplay :=
  ∀ m ≤ Q - 6, real (machinePrograms images2752) (key i j) (S.linkHash u i j)
    (S.linkService u) (S.B.tree u) m =
      Run (S.linkService u) (S.B.tree u) (S.B.labels u) m

theorem paid_draw_key :
    drawKey S.B (u.val,i,j) =
      Pk.pkRootOf (S.paidAt u i j).pair (S.paidAt u i j).keyC := by
  letI := S.memberTab
  exact link_generated S.rows Q (sites a Q) S.back S.paidLeaf u i j (bank a Q)
    (directScan S.d (bank a Q) Q (sites a Q) S.back u i j)

variable (ag : S.linkReplay u i j)

include ag in
theorem observed_read {q : Query} (seen : S.linkSeen u i j q) (free : S.linkFree u i j q) :
    ∃ m, S.readAt u i j m q (S.linkHash u i j q) := by
  unfold linkReplay at ag
  unfold linkSeen at seen
  obtain ⟨m,k,es,r,lt,run,miss,_,_⟩ := first_ask ag seen
  refine ⟨⟨m,lt⟩,⟨k,es,r,?_,free,miss⟩,?_⟩
  · rw [S.B.hd u i j]
    exact run
  · exact congrFun (Expanded.oracle_eq S.P S.back u i j).symm q

include ag in
theorem observed_stage {q : Query} {x : BitVec 256} {C : Prop}
    (seen : S.linkSeen u i j q) (reply : S.linkHash u i j q = x)
    (fixed : ¬ S.linkFree u i j q → C) :
    C ∨ ∃ m, S.readAt u i j m q x := by
  by_cases free : S.linkFree u i j q
  · rw [← reply]
    exact .inr (S.observed_read u i j ag seen free)
  · exact .inl (fixed free)

variable (off : ¬ S.paidL u.val i j)

include ag off in
theorem observed_key (p : Startup.Node × Startup.Node) (x y z : BitVec 256)
    (matchKey : Pk.pkRootOf p z = drawKey S.B (u.val,i,j))
    (r₁ : S.linkSeen u i j (Pk.merge p)) (r₂ : S.linkSeen u i j (Pk.repeatQ 0 x))
    (r₃ : S.linkSeen u i j (Pk.repeatQ 1 y))
    (a₁ : S.linkHash u i j (Pk.merge p) = x) (a₂ : S.linkHash u i j (Pk.repeatQ 0 x) = y)
    (a₃ : S.linkHash u i j (Pk.repeatQ 1 y) = z)
    (f₁ : ¬ S.linkFree u i j (Pk.merge p) → Pk.merge p = Pk.merge (S.paidAt u i j).pair)
    (f₂ : ¬ S.linkFree u i j (Pk.repeatQ 0 x) →
      Pk.repeatQ 0 x = Pk.repeatQ 0 (S.paidAt u i j).keyA)
    (f₃ : ¬ S.linkFree u i j (Pk.repeatQ 1 y) →
      Pk.repeatQ 1 y = Pk.repeatQ 1 (S.paidAt u i j).keyB) :
    p = (S.paidAt u i j).pair ∨ ∃ k m n, k < m ∧ m < n ∧ S.readAt u i j k (Pk.merge p) x ∧
      S.readAt u i j m (Pk.repeatQ 0 x) y ∧ S.readAt u i j n (Pk.repeatQ 1 y) z :=
  S.paid_key_match u i j off p x y z (matchKey.trans (S.paid_draw_key u i j))
    (S.observed_stage u i j ag r₁ a₁ f₁) (S.observed_stage u i j ag r₂ a₂ f₂)
    (S.observed_stage u i j ag r₃ a₃ f₃)

include ag off in
theorem observed_leaf (p : Packet) (x y : BitVec 256) (v : Fin (2^128))
    (width : _root_.Alias29.U2752.LeafAnswer.width p.layer = 119)
    (selNode : (S.paidAt u i j).node p.layer.val p.tree.toNat (p.leaf % 4096) =
      some (BitVec.ofNat 129 v.val))
    (low : (_root_.Alias29.U2752.LeafAnswer.node p.layer y).toNat % 2^128 = v.val)
    (r₁ : S.linkSeen u i j p.query) (r₂ : S.linkSeen u i j (p.repeatQuery x))
    (a₁ : S.linkHash u i j p.query = x) (a₂ : S.linkHash u i j (p.repeatQuery x) = y)
    (f₁ : ¬ S.linkFree u i j p.query →
      (S.paidAt u i j).slot p = some p.query ∧ x = (S.paidAt u i j).W p.query)
    (f₂ : ¬ S.linkFree u i j (p.repeatQuery x) →
      ∃ q, (S.paidAt u i j).slot p = some q ∧
        LinkReadout.step q ((S.paidAt u i j).W q) = some (p.repeatQuery x)) :
    ((S.paidAt u i j).slot p = some p.query ∧ x = (S.paidAt u i j).W p.query) ∨
    ∃ k m, k < m ∧ S.readAt u i j k p.query x ∧ S.readAt u i j m (p.repeatQuery x) y :=
  S.paid_leaf_match u i j off p x y v width selNode low
    (S.observed_stage u i j ag r₁ a₁ f₁) (S.observed_stage u i j ag r₂ a₂ f₂)

#print axioms paid_draw_key
#print axioms observed_read
#print axioms observed_stage
#print axioms observed_key
#print axioms observed_leaf
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
