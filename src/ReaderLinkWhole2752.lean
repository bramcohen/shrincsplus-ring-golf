import ReaderLinkSignSetup2752

/-! ReaderLinkWhole2752. -/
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

def fullFrame (z : Ω × Half × Half) :=
  frame (allScan (secret (a := a) (E := E)) D) (u.index z).1 (lastTableAt Y z)

theorem fullTree_eq (z : Ω × Half × Half) :
    frameTree Q (fullFrame u z) = treeAt a Q (Y.coins z.1) (drawKey Y z) := by
  unfold frameTree fullFrame
  change treeAt a Q (tape (u.index z).1)
    (actualKey (secret (u.index z).1) _) = _
  rw [← all_key secret (u.index z).1 (lastTableAt Y z), u.secretAt, ← u.tapeAt]
  rfl

def fullReply (e : Frame (Basis a E) D) : Reply size :=
  fun _ m => evalWithAnswerFn (extend D ∅ e.2.2) (programs .sign (secret e.1,m))

def fullScan (n : ℕ) (e : Frame (Basis a E) D) :=
  sessionScan (fullReply e) (frameTree n e) D (n-6)

variable (service : Ω → Service size K) (rules : Frame (Basis a E) D → Records)

def observed (z : Ω × Half × Half) (j : ℕ) :=
  realCell programs (key z.2.1 z.2.2) (service z.1)
    (treeAt a Q (Y.coins z.1) (drawKey Y z)) (lastTableAt Y z) j

theorem scan_eq (z : Ω × Half × Half) (i : Fin (Q-6)) :
    (fullScan Q (fullFrame u z)).ask (lastTableAt Y z) i =
      observed (Y := Y) (a := a) service z i.val := by
  unfold fullScan observed realCell
  rw [fullTree_eq]
  apply congrArg (address D)
  apply replay_real
  intro j _
  suffices ∀ s, matchesSign (fullReply (fullFrame u z)) programs
      (key z.2.1 z.2.2) (extend D ∅ (lastTableAt Y z)) s from this _
  intro s
  rcases s with ⟨raw,es⟩
  cases raw with
  | done | ask => trivial
  | sign m k =>
    exact (all_sign secret (u.index z).1 (lastTableAt Y z) m).symm

def wholeRead (z : Ω × Half × Half) (i : Fin (Q-6)) (q : Query) (v : BitVec 256) :=
  q ∈ hidden D (fullFrame u z).2.1.val ∧
    ∃ c : ↥D, observed (Y := Y) (a := a) service z i.val = some c ∧
      (∀ j < i.val, observed (Y := Y) (a := a) service z j ≠ some c) ∧
      c.val = q ∧ lastTableAt Y z c = v

def wholeException (z : Ω × Half × Half) :=
  (rules (fullFrame u z)).Exception (wholeRead u service z)

theorem whole_population (cap : Q-6 ≤ 2^127) :
    (∑ w, ∑ i, ∑ j, ind (wholeException u service rules (w,i,j))) ≤
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2) := by
  let pre := allScan (secret (a := a) (E := E)) D
  refine pool_bound u (profile pre (fullScan Q) rules) _ cap ?_
  intro w i j hit
  rw [event_eq]
  unfold ind
  apply if_pos
  let z := (w,i,j)
  change (rules (fullFrame u z)).Exception
    (freshRead pre (fullScan Q) (u.index z).1 (lastTableAt Y z))
  refine enlarge _ ?_ (show wholeException u service rules z from hit)
  rintro l q v ⟨mem,c,ask,early,cq,cv⟩
  let A := fullScan Q (fullFrame u z)
  refine ⟨mem,c,(A.first_iff (lastTableAt Y z) l c).mpr
    ⟨(scan_eq u service z l).trans ask,?_⟩,cq,cv⟩
  exact fun k hk he => early k.val hk ((scan_eq u service z k).symm.trans he)

#print axioms fullTree_eq
#print axioms scan_eq
#print axioms whole_population
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
