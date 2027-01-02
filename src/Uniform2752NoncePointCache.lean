import Uniform2752NoncePointOwner

/-! NoncePointCache2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow

open Short2755.Primary.RootGame.FitsCert (P)
open Count (Snapshot)
open RiscvZkvm.Rv64
open Physical (Slot)
open Uniform2754.Calls.Wire (Ring)

namespace PointOwner
variable {X : PointOwner} {m : Menu Supplier.Var} {sk : SecretKey}
    {G : ReaderGateP size Empty Supplier.Var} {D : Finset Query} {h g : Hash}

theorem pointCacheOffMask (fit : X.Fits h m) (att : Attached m X.seed h sk G)
    (hb : Bank.book ⊆ D) (off : ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = h q) :
    X.table g = X.table h ∧ X.requests g = X.requests h ∧ X.quarter g = X.quarter h := by
  let H : Hash := fun q => if q ∈ D ∧ q ∉ freeP G.fams G.Δ G.sk then G.T q else g q
  have keep : Keeps G D H := fun q mem no => if_pos ⟨mem,no⟩
  have pass (q : Query) (eq : H q = h q) : g q = h q := by
    by_cases hit : q ∈ D ∧ q ∉ freeP G.fams G.Δ G.sk
    · exact off q hit.1 hit.2
    · exact (show H q = g q from if_neg hit).symm.trans eq
  have inactive (p : P) (no : ¬ (X.requests h).active p) :=
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.passInactive att keep hb (p := p) (by rw [fit.active]; exact no) pass
      fit.fixed (fit.record p no)
  have tab : X.table g = X.table h := by
    funext p
    by_cases live : (X.requests h).active p
    · obtain ⟨r,ok⟩ := live.1
      change X.table h p = some r at ok
      exact (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.passActive att keep hb pass fit.fixed (p := p) (b := X.start p)
        (W := X.higher p) ok (fit.examinedRank live ok)).trans ok.symm
    · obtain ⟨focus,vec⟩ := inactive p live
      unfold table _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed
      rw [focus,vec]
  have present : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.PresentEq (X.table h) (X.vector g) (X.vector h) := by
    intro p r ok o u k i mem
    by_cases live : (X.requests h).active p
    · exact _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.passExamined att keep hb pass (fit.examinedRank live ok o u i mem) k
    · exact congrFun (congrFun (congrFun (congrFun (inactive p live).2 o) u) k) i
  have req : X.requests g = X.requests h := by
    unfold requests
    rw [tab]
    exact present.cache_eq (fun _ _ yes => X.covered h yes) _ _
  refine ⟨tab,req,?_⟩
  simp only [quarter,tab,req,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.passZeros att keep hb pass]

#print axioms pointCacheOffMask
end PointOwner
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
