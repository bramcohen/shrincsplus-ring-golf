import ReaderLinkMixed2752
import ReaderLinkSelected2752
import ReaderLinkedLeafRecordSource2752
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


open _root_.Alias29.Images.Pk (pkRootOf)

variable (service : Ω → Service size K)
    (paid : {w // Y.usable w} → Half → Half → Records)


open _root_.Alias29.Images

theorem clear_candidate (w : {w // Y.usable w}) (i j : Half)
    (off : ¬ shared u service paid (w.val,i,j)) :
    ∃ R, candidate u paid (fullFrame u (w.val,i,j)) R ∧
      ¬ R.Exception (wholeRead u service (w.val,i,j)) := by
  have neg : ¬ ∀ R, candidate u paid (fullFrame u (w.val,i,j)) R →
      R.Exception (wholeRead u service (w.val,i,j)) := fun h => off ⟨w.property,h⟩
  obtain ⟨R,h⟩ := not_forall.mp neg
  exact ⟨R,not_imp.mp h⟩

open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.PacketClassifier

theorem leaf_transfer (A R : Records) {read : Fin N → Query → BitVec 256 → Prop}
    (clear : ¬ R.Exception read) (p : Packet) (x y : BitVec 256)
    (width : LeafAnswer.width p.layer = 119)
    (node : A.node p.layer.val p.tree.toNat (p.leaf % 4096) = some (LeafAnswer.node p.layer y))
    (first : (A.slot p = some p.query ∧ x = A.W p.query) ∨ ∃ i, read i p.query x)
    (second : (∃ q, A.slot p = some q ∧ step q (A.W q) = some (p.repeatQuery x)) ∨
      ∃ j, read j (p.repeatQuery x) y)
    (single : ∀ i, read i p.query x → A.prescribed p.query = some x.toFin →
      R.prescribed p.query = some x.toFin)
    (double : ∀ i j, read i p.query x → read j (p.repeatQuery x) y → ¬ i < j →
      ∀ b, A.node p.layer.val p.tree.toNat (p.leaf % 4096) = some b →
        R.node p.layer.val p.tree.toNat (p.leaf % 4096) = some b) :
    (A.slot p = some p.query ∧ x = A.W p.query) ∨
    ∃ i j, i < j ∧ read i p.query x ∧ read j (p.repeatQuery x) y := by
  rcases first with fixed | ⟨i,ri⟩
  · exact .inl fixed
  rcases second with ⟨q,hq,go⟩ | ⟨j,rj⟩
  · have hit : A.prescribed p.query = some (A.W q).toFin := by
      rw [A.leaf_prescribed]
      unfold Records.slot at hq
      simp only [hq, Option.map_some]
    exact (clear (.inl ⟨i,p.query,x,ri,single i ri
      (A.successor_match _ _ _ _ _ hit (leaf_steps p x y).1 go)⟩)).elim
  · refine .inr ⟨i,j,?_,ri,rj⟩
    by_contra h
    exact clear (.inr (.inl ⟨i,j,p,x,y,_,ri,rj,h,width,double i j ri rj h _ node,rfl⟩))

open _root_.Uniform2752.Reuse.Mask.LogRows (Cylinders Opp)
open _root_.Alias29.Shortage (Ans)

theorem support_transfer {J : Type} {l : ℕ} (C : Cylinders J l)
    (v v' : J → Ans) (e : (J → Option Ans) × Opp l)
    (hit : C.matchedRecord v = some e)
    (same : ∀ j a, e.1 j = some a → v' j = v j) :
    C.matchedRecord v' = some e := by
  obtain ⟨ok,matched⟩ := (C.matchedRecord_eq_some_iff v e).mp hit
  exact (C.matchedRecord_eq_some_iff v' e).mpr
    ⟨ok,fun j a h => (same j a h).trans (matched j a h)⟩

#print axioms clear_candidate
#print axioms leaf_transfer
#print axioms support_transfer
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
