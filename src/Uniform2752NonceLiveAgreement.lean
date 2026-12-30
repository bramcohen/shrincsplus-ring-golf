import Uniform2752NonceLiveProjection
import Uniform2752NonceActiveVector

/-! Compare successful snapshots only on the ranks they use. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open _root_.Alias29.U2752.Coupled (dest_same)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classify_merge classify_repeat)
open Uniform2752.Reader.PlaceLayers (cls clsK)
attribute [local irreducible] classifyQuery
variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query}


open Uniform2754.Calls.Wire (Ring widen)
open Physical (packed)
variable {p : P} (a : Attached d S h sk G) (keep : Keeps G D H)
    (hb : Bank.book ⊆ D) (off : ¬ d.active p)

open Count (Vectors Reading)
open Physical (Slot)
variable {L M : Vectors}

def ReplayLive (L : Vectors) (p : P) (sk : SecretKey) (H : Hash) : Prop :=
  ∀ yes : L.success p, ∀ o t i, yes.choose.2.2.present o t i → ∀ k,
    Count.vectorAt p (Count.physicalZeros sk H p) H o t k i = L p o t k i

def Controls (L M : Vectors) (p : P) : Prop :=
  (L.success p ↔ M.success p) ∧ ∀ (y : L.success p) (z : M.success p),
    Count.Vectors.SameControl y.choose z.choose

theorem VectorReads.liveAgreement {z : P} {q : Hash} {h₁ h₂ : Supplier.Hide}
    (u : VectorReads L) (v : VectorReads M)
    (left : ReplayLive L z sk H) (right : ReplayLive M z sk q)
    (bank : Bank.book ⊆ D) (ne : z ≠ p) (same : ∀ r ∈ D, Away p r → H r = q r)
    (ctrl : Controls L M z)
    (hid : ∀ s : Slot, s.p = widen (packed z) → ∀ es, h₁ es s ↔ h₂ es s) :
    Supplier.Agrees z u.requests.cache v.requests.cache h₁ h₂ := by
  have pair (s : Slot) :
      Count.Vectors.observedPair (L.matchesAt z) s =
      Count.Vectors.observedPair (M.matchesAt z) s := by
    unfold Count.Vectors.observedPair
    by_cases ys : ∃ a, L.matchesAt z a
    · have zs : ∃ b, M.matchesAt z b := ctrl.1.mp ys
      rw [dif_pos ys,dif_pos zs]
      have c := ctrl.2 ys zs
      refine Count.Vectors.projectedPair ys.choose_spec zs.choose_spec c ?_ s
      intro o t i hi k
      have eq := Count.vectorAway bank sk ne same
      exact (left ys o t i hi k).symm.trans
        ((congrArg (fun f : MenuRisk.Width.Labels (Count.width z) Count.Alphabet =>
          f o t k i) eq).trans (right zs o t i ((c.1 o t i).mp hi) k))
    · have no : ¬ ∃ b, M.matchesAt z b := fun x => ys (ctrl.1.mpr x)
      rw [dif_neg ys,dif_neg no]
  refine u.agreesOf v ctrl.1 ?_ ?_ hid
  · intro s pos
    rw [L.lookupAt z s pos,M.lookupAt z s pos,← L.observedFst,← M.observedFst,pair s]
  · intro s pos
    rw [L.chosenAt s pos,M.chosenAt s pos,pair s]

#print axioms VectorReads.liveAgreement

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
