import ReaderLinkPrefix2752

/-! ReaderLinkSession2752. -/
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

def frameTree (n : ℕ) (e : Frame (Basis a E) D) :=
  treeAt a n (tape e.1) (actualKey (secret e.1) (extend D ∅ e.2.2))

def poolFrame (z : Ω × Half × Half) :=
  frame (keyScan (secret (a := a) (E := E)) D) (u.index z).1 (lastTableAt Y z)

theorem frameTree_eq (z : Ω × Half × Half) :
    frameTree Q (poolFrame u z) = treeAt a Q (Y.coins z.1) (drawKey Y z) := by
  unfold frameTree poolFrame
  change treeAt a Q (tape (u.index z).1)
    (actualKey (secret (u.index z).1) _) = _
  rw [← key_eq secret (u.index z).1 (lastTableAt Y z), u.secretAt, ← u.tapeAt]
  rfl

def publicScan (n : ℕ) (e : Frame (Basis a E) D) :=
  sessionScan (cachedReply programs (secret e.1) (extend D ∅ e.2.2))
    (frameTree n e) D (n-6)

variable (service : Ω → Service size K) (rules : Frame (Basis a E) D → Records)

def prefixException (z : Ω × Half × Half) :=
  (rules (poolFrame u z)).Exception (N := Q-6)
    (prefixRead programs (key z.2.1 z.2.2) (service z.1)
      (treeAt a Q (Y.coins z.1) (drawKey Y z)) (lastTableAt Y z) (poolFrame u z).2.1.val)

theorem prefix_population :
    (Q-6 ≤ 2^127) →
    (∑ w, ∑ i, ∑ j, ind (prefixException u service rules (w,i,j))) ≤
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2) := by
  intro cap
  let pre := keyScan (secret (a := a) (E := E)) D
  refine pool_bound u (profile pre (publicScan Q) rules) _ cap ?_
  intro w i j hit
  rw [event_eq]
  unfold ind
  apply if_pos
  let z := (w,i,j)
  change (rules (poolFrame u z)).Exception
    (freshRead pre (publicScan Q) (u.index z).1 (lastTableAt Y z))
  refine enlarge _ ?_ (show prefixException u service rules z from hit)
  intro l q v read
  change q ∈ hidden D (poolFrame u z).2.1.val ∧
    (publicScan Q (poolFrame u z)).trace.read (lastTableAt Y z) l q v
  unfold publicScan
  rw [frameTree_eq]
  exact prefix_read programs (key i j) (service w) _ (lastTableAt Y z)
    (poolFrame u z).2.1.val l q v read

#print axioms frameTree_eq
#print axioms prefix_population
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
