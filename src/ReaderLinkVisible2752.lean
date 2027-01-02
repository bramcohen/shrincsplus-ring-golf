import ReaderLinkSigner2752
import ReaderLinkObstruction2752
import ReaderLinkFixed2752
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

open Uniform2754.Compiler
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2754.Images (request)
open _root_.Uniform2752.Reader.PM (Tab)
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
namespace Exposure
open PoolReadout (Basis secret tape)
variable {Ω V E K : Type} [Fintype Ω] [Fintype E] {D : Finset Query} {Q : ℕ}
    {a : Adversary size} {Y : Draw Ω Empty V (Q-6) D}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout Y a sites E)
open OracleComp


open _root_.Uniform2752.Reader.Program (queryList)

theorem frame_visible (z z' : Ω × Half × Half) (eq : fullFrame u z = fullFrame u z')
    (q : D) (visible : q.val ∉ hidden D (fullFrame u z).2.1.val) :
    lastTableAt Y z q = lastTableAt Y z' q := by
  have visible' : q.val ∉ hidden D (fullFrame u z').2.1.val := by rw [← eq]; exact visible
  have h : (fullFrame u z).2.2 q = (fullFrame u z').2.2 q := by rw [eq]
  exact (show (fullFrame u z).2.2 q = lastTableAt Y z q from if_neg visible).symm.trans
    (h.trans (show (fullFrame u z').2.2 q = lastTableAt Y z' q from if_neg visible'))

theorem signed_visible (z z' : Ω × Half × Half) (eq : fullFrame u z = fullFrame u z')
    (q : Query) (mem : q ∈ D)
    (sign : ∃ m, q ∈ queryList (extend D ∅ (lastTableAt Y z))
      (programs .sign (key z.2.1 z.2.2,m))) :
    lastTableAt Y z ⟨q,mem⟩ = lastTableAt Y z' ⟨q,mem⟩ := by
  refine frame_visible u z z' eq ⟨q,mem⟩ ?_
  intro h
  apply (mem_filter.mp h).2.1
  apply (all_used secret (u.index z).1 (lastTableAt Y z) q).mpr
  rw [u.secretAt]
  exact ⟨mem,.inl sign⟩

#print axioms frame_visible
#print axioms signed_visible
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PhysicalTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped Classical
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


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind Run)
open Short2755.Windows (floorQ)
open LinkReadout
open _root_.Alias29.Images
set_option synthInstance.maxSize 35000
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (past)
open Exposure

variable (w : {w // S.B.usable w}) (i j : Half)


open _root_.Alias29.Contest (extend)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (programs)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (OnDraw scopeWalk)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (first_ask)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (rawScope)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (treeKind)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)


open PoolReadout (secret)

theorem paid_signed_word (v : {v // S.B.usable v}) (k l : Half)
    (eq : fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j) =
      fullFrame (Q := Q) (Y := S.B) S.readout (v.val,k,l))
    {q : Query} (mem : q ∈ domain a Q) (tree : treeKind (classifyQuery q))
    (left : (S.paidMenu w).keep q) (right : (S.paidMenu v).keep q)
    (sign : S.signerAt w i j q) :
    (S.paidAt w i j).W q = (S.paidAt v k l).W q := by
  letI := S.memberTab
  have h := signed_visible (Q := Q) (Y := S.B) S.readout (w.val,i,j) (v.val,k,l)
    eq q mem sign
  have act : S.linkHash w i j q = S.linkHash v k l q := by
    unfold lastTableAt at h
    rw [Draw.lastTable,Draw.lastTable] at h
    simp only [dif_pos w.property,dif_pos v.property] at h
    exact h
  exact (S.retained_fixed w i j left tree (S.tree_not_free w i j tree)).2.symm.trans
    (act.trans (S.retained_fixed v k l right tree (S.tree_not_free v k l tree)).2)

#print axioms paid_signed_word
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
