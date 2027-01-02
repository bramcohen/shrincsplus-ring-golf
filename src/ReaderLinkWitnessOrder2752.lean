import ReaderLinkWitness2752

/-! ReaderLinkWitnessOrder2752. -/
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
open _root_.Alias29.U2752.Verifier.Leaf (Packet)


variable (w : {w // Y.usable w}) (i j : Half)
    (off : ¬ shared u service paid (w.val,i,j))

include off in
theorem avoid_single (k : Fin (Q-6)) (q : Query) (v : BitVec 256)
    (read : wholeRead u service (w.val,i,j) k q v)
    (fixed : ∀ R, candidate u paid (fullFrame u (w.val,i,j)) R →
      R.prescribed q = (paid w i j).prescribed q) :
    (paid w i j).prescribed q ≠ some v.toFin := by
  intro eq
  exact off ⟨w.property,fun R h => .inl ⟨k,q,v,read,(fixed R h).trans eq⟩⟩

include off in
theorem double_order (k l : Fin (Q-6)) (p : Packet) (x y : BitVec 256)
    (first : wholeRead u service (w.val,i,j) k p.query x)
    (second : wholeRead u service (w.val,i,j) l (p.repeatQuery x) y)
    (width : _root_.Alias29.U2752.LeafAnswer.width p.layer = 119)
    (fixed : ∀ R, candidate u paid (fullFrame u (w.val,i,j)) R →
      R.node p.layer.val p.tree.toNat (p.leaf % 4096) =
      (paid w i j).node p.layer.val p.tree.toNat (p.leaf % 4096))
    (target : (paid w i j).node p.layer.val p.tree.toNat (p.leaf % 4096) =
      some (_root_.Alias29.U2752.LeafAnswer.node p.layer y)) : k < l := by
  by_contra bad
  exact off ⟨w.property,fun R h => .inr (.inl
    ⟨k,l,p,x,y,_,first,second,bad,width,(fixed R h).trans target,rfl⟩)⟩

include off in
theorem triple_order (valid : ∀ (b : {w // Y.usable w}) (s t : Half),
    drawKey Y (b.val,s,t) = pkRootOf (paid b s t).pair (paid b s t).keyC)
    (k l m : Fin (Q-6)) (p : _root_.Alias29.Images.Startup.Node × _root_.Alias29.Images.Startup.Node)
    (x y z : BitVec 256)
    (first : wholeRead u service (w.val,i,j) k (Pk.merge p) x)
    (second : wholeRead u service (w.val,i,j) l (Pk.repeatQ 0 x) y)
    (third : wholeRead u service (w.val,i,j) m (Pk.repeatQ 1 y) z)
    (target : pkRootOf p z = drawKey Y (w.val,i,j)) : k < l ∧ l < m := by
  by_contra bad
  exact off ⟨w.property,fun R h => .inr (.inr
    ⟨k,l,m,p,x,y,z,first,second,third,bad,target.trans (shared_key u paid valid _ R h)⟩)⟩

#print axioms avoid_single
#print axioms double_order
#print axioms triple_order
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
