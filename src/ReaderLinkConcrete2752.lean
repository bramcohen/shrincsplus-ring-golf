import ReaderLinkCompiled2752
import ReaderConcretePopulation2752

/-! Link-event supplier on the concrete expanded carrier. -/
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

abbrev LinkMember := Member (F a Q input) (tg a Q input sel).T a (domain a Q)
  (Tp (min 4 (Q - 2)) × Fin S.dk.N)

variable (leaf : S.LinkMember → Half → Half → LeafRecords)

def links : S.LinkMember → Half → Half → Records :=
  letI := S.memberTab
  linkRecords S.rows leaf

def linkedL : S.P.space (Q - 6) → Half → Half → Prop :=
  Expanded.event S.P (S.links leaf)

theorem linkedL_pop (hi : Q - 2 ≤ 2^127) :
    (∑ ω, ∑ i, ∑ j, ind (S.linkedL leaf ω i j)) ≤
    ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
      (6 * ((Q - 6 : ℕ) : ℚ) * floorQ ^ 2) :=
  Expanded.bound S.P (S.links leaf) (N := Q - 6) (by omega)

theorem linkedL_off (w : S.P.space (Q - 6)) (i j : Half) (no : ¬ S.B.usable w) :
    ¬ S.linkedL leaf w i j := by
  intro bad
  obtain ⟨h,_⟩ := (Expanded.event_iff S.P (S.links leaf) S.back w i j).mp bad
  exact no h

variable (u : {w // S.B.usable w}) (i j : Half)

def linkAt := S.links leaf (((S.P.link (Q - 6)).symm u).1) i j

def readAt := Records.publicRead (S.B.gate u i j) (S.B.tree u) (S.B.labels u)
  (S.B.gate u i j).T (S.B.suffix u)

theorem linkedL_iff :
    S.linkedL leaf u.val i j ↔ (S.linkAt leaf u i j).Exception (S.readAt u i j) := by
  rw [linkedL, Expanded.event_iff S.P (S.links leaf) S.back]
  exact ⟨fun ⟨_,bad⟩ => bad,fun bad => ⟨u.property,bad⟩⟩

variable (off : ¬ S.linkedL leaf u.val i j)

include off in
theorem not_prescribed {k : Fin (Q - 6)} {q : Query} {a₁ : BitVec 256}
    (hit : S.readAt u i j k q a₁) :
    (S.linkAt leaf u i j).prescribed q ≠ some a₁.toFin :=
  fun eq => off ((S.linkedL_iff leaf u i j).mpr (.inl ⟨k,q,a₁,hit,eq⟩))

include off in
theorem leaf_order {k m : Fin (Q - 6)} {p : Packet} {x y : BitVec 256} {z : BitVec 129}
    (first : S.readAt u i j k p.query x) (second : S.readAt u i j m (p.repeatQuery x) y)
    (width : _root_.Alias29.U2752.LeafAnswer.width p.layer = 119)
    (selNode : (S.linkAt leaf u i j).node p.layer.val p.tree.toNat (p.leaf % 4096) = some z)
    (eq : _root_.Alias29.U2752.LeafAnswer.node p.layer y = z) : k < m := by
  by_contra hbad
  exact off ((S.linkedL_iff leaf u i j).mpr
    (.inr (.inl ⟨k,m,p,x,y,z,first,second,hbad,width,selNode,eq⟩)))

include off in
theorem key_order {k m n : Fin (Q - 6)} {p : Startup.Node × Startup.Node}
    {x y z : BitVec 256} (first : S.readAt u i j k (Pk.merge p) x)
    (second : S.readAt u i j m (Pk.repeatQ 0 x) y)
    (third : S.readAt u i j n (Pk.repeatQ 1 y) z)
    (eq : Pk.pkRootOf p z = Pk.pkRootOf (S.linkAt leaf u i j).pair (S.linkAt leaf u i j).keyC) :
    k < m ∧ m < n := by
  by_contra hbad
  exact off ((S.linkedL_iff leaf u i j).mpr
    (.inr (.inr ⟨k,m,n,p,x,y,z,first,second,third,hbad,eq⟩)))

#print axioms linkedL_pop
#print axioms linkedL_off
#print axioms linkedL_iff
#print axioms not_prescribed
#print axioms leaf_order
#print axioms key_order
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
