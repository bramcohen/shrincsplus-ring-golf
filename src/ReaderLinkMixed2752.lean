import ReaderLinkRootFrame2752

/-! Mixed canonical and first-read key paths. -/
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

def canonical (e : Frame (Basis a E) D) : KeyInfo :=
  evalWithAnswerFn (extend D ∅ e.2.2) (enriched (secret e.1))

theorem canonical_eq (z : Ω × Half × Half) :
    canonical (fullFrame u z) =
      evalWithAnswerFn (extend D ∅ (lastTableAt Y z)) (enriched (key z.2.1 z.2.2)) :=
  (setup_info secret (u.index z).1 (lastTableAt Y z)).symm

theorem mixed_order
    (valid : ∀ (w : {w // Y.usable w}) (i j : Half),
      drawKey Y (w.val,i,j) = pkRootOf (paid w i j).pair (paid w i j).keyC)
    (info : ∀ (w : {w // Y.usable w}) (i j : Half),
      canonical (fullFrame u (w.val,i,j)) = (paid w i j).info)
    (w : {w // Y.usable w}) (i j : Half) (off : ¬ shared u service paid (w.val,i,j))
    (p : Startup.Node × Startup.Node) (x y z : BitVec 256)
    (eq : pkRootOf p z = drawKey Y (w.val,i,j))
    (first : Pk.merge p = Pk.merge (paid w i j).pair ∨
      ∃ k, wholeRead u service (w.val,i,j) k (Pk.merge p) x)
    (second : Pk.repeatQ 0 x = Pk.repeatQ 0 (paid w i j).keyA ∨
      ∃ l, wholeRead u service (w.val,i,j) l (Pk.repeatQ 0 x) y)
    (third : Pk.repeatQ 1 y = Pk.repeatQ 1 (paid w i j).keyB ∨
      ∃ m, wholeRead u service (w.val,i,j) m (Pk.repeatQ 1 y) z) :
    p = (paid w i j).pair ∨ ∃ k l m, k < l ∧ l < m ∧
      wholeRead u service (w.val,i,j) k (Pk.merge p) x ∧
      wholeRead u service (w.val,i,j) l (Pk.repeatQ 0 x) y ∧
      wholeRead u service (w.val,i,j) m (Pk.repeatQ 1 y) z := by
  have neg : ¬ ∀ R, candidate u paid (fullFrame u (w.val,i,j)) R →
      R.Exception (wholeRead u service (w.val,i,j)) := fun h => off ⟨w.property,h⟩
  obtain ⟨R,h⟩ := not_forall.mp neg
  obtain ⟨mem,clear⟩ := not_imp.mp h
  have pk := eq.trans (shared_key u paid valid _ R mem)
  have fields : R.info = (paid w i j).info := by
    obtain ⟨b,s,t,he,rfl⟩ := mem
    rw [← info b s t,he,info]
  have pair : R.pair = (paid w i j).pair := congrArg Prod.fst fields
  have ka : R.keyA = (paid w i j).keyA := congrArg (fun e : KeyInfo => e.2.1) fields
  have kb : R.keyB = (paid w i j).keyB := congrArg (fun e : KeyInfo => e.2.2) fields
  rw [← pair] at first ⊢
  rw [← ka] at second
  rw [← kb] at third
  exact R.selected_pair clear p x y z pk first second third

#print axioms canonical_eq
#print axioms mixed_order
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
