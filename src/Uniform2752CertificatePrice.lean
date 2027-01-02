import SignLogCapMomentReplayPrice2752
import SignLogCapMomentSharedConcrete2752
import SignLogCapMomentSetup2752
import SignLogCapMomentLift2752
import Top2752KeygenTieFull

/-! Per-key inputs of the price premise of Uniform2752Certificate2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

/-- CERT.3.2.ASM with the installed key path, fit and key moment. -/
theorem certificate_price (D : SecretKey → Finset Query) (p : SecretKey → Sheet)
    (t : ∀ sk, Message → Trace (D sk → BitVec 256))
    (cover : ∀ sk, footprint (liftM (KeygenTie.plan.tree sk) : OracleComp World _) ⊆ D sk)
    (covers : ∀ sk m, footprint (liftM (images2752.run .sign (sk, m)) : OracleComp World _) ⊆ D sk)
    (setup : ∀ sk, SetupTrace images2752 sk KeygenTie.plan (traceOfMsg (t sk)))
    (laws : ∀ sk m, StageLaws (p sk) (t sk m))
    (replay : ∀ sk m, Replay (p sk) (t sk m))
    (owner : ∀ sk m, OwnerCost (p sk) (t sk m)) :
    ∀ sk : SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ) ^ 16 := by
  intro sk
  exact sign_price_of_msg_traces (s := images2752) (signer := images2752)
    (b := KeygenTie.budgetOf (KeygenTie.tie sk)) (d := KeygenTie.plan) (sk := sk)
    (p sk) (t sk) (KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk))
    (KeygenTie.tie_fits sk) (cover sk) (KeygenTie.moment_2752 sk) (covers sk)
    (setup sk) (laws sk) (replay sk) (owner sk)

#print axioms certificate_price
/-- Cover the installed key and every message with one finite table per key. -/
def certificate_domain (sk : SecretKey) : Finset Query :=
  footprint (liftM (KeygenTie.plan.tree sk) : OracleComp World _) ∪
    Finset.univ.biUnion (fun m : Message =>
      footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _))

def sheet_trace {X : Type} [Fintype X] (p : Sheet) (t : Trace X) : Trace X :=
  ⟨t.fee, t.live, t.kind, sheetInner p t.fee t.live⟩

structure CertificateSegments (X : Type) where
  fee0 : X → ℕ
  stepFee : ℕ → X → ℕ
  live0 : X → Option Level
  nextLive : ℕ → X → Level → Option Level
  kind : ℕ → X → Kind

def CertificateSegments.trace {X : Type} (s : CertificateSegments X) : Trace X :=
  let live := segmentLive s.live0 s.nextLive
  ⟨segmentFee s.fee0 s.stepFee live, live, s.kind, fun _ _ _ => 0⟩

theorem CertificateSegments.frozen {X : Type} [Fintype X] (s : CertificateSegments X)
    (p : Sheet) (i : ℕ) (x : X) (halt : s.trace.live i x = none) :
    quote p (sheet_trace p s.trace) (i+1) x ≤ quote p (sheet_trace p s.trace) i x :=
  frozen_of_segments p s.fee0 s.stepFee s.live0 s.nextLive s.kind
    (sheet_trace p s.trace).inner i x halt

#print axioms CertificateSegments.frozen

/-- The canonical inner values discharge both intermediate stages and owner cost. -/
theorem price_of_sheet (p : Sheet)
    (raw : ∀ sk, Message → Trace (certificate_domain sk → BitVec 256))
    (setup : ∀ sk, SetupTrace images2752 sk KeygenTie.plan
      (traceOfMsg (fun m => sheet_trace p (raw sk m))))
    (frozen : ∀ sk m i, i < 2^25 → ∀ x, (raw sk m).live i x = none →
      quote p (sheet_trace p (raw sk m)) (i+1) x ≤ quote p (sheet_trace p (raw sk m)) i x)
    (skip : ∀ sk m i, i < 2^25 → ∀ j,
      part p (sheet_trace p (raw sk m)) i j .skip ≤ weight (sheet_trace p (raw sk m)) i j * p.skip j)
    (fresh : ∀ sk m i, i < 2^25 → ∀ j,
      let t := sheet_trace p (raw sk m)
      part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j)
    (replay : ∀ sk m, Replay p (sheet_trace p (raw sk m))) :
    ∀ sk : SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ) ^ 16 := by
  refine certificate_price certificate_domain (fun _ => p)
    (fun sk m => sheet_trace p (raw sk m)) ?_ ?_ setup ?_ ?_ ?_
  · exact fun _ _ h => Finset.mem_union.mpr (.inl h)
  · exact fun _ m _ h => Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, h⟩))
  · intro sk m
    let t := raw sk m
    exact ⟨frozen sk m, skip sk m, ht0_sheetInner p t.fee t.live t.kind,
      ht1_sheetInner p t.fee t.live t.kind, fresh sk m⟩
  · exact replay
  · intro sk m
    let t := raw sk m
    exact ownerCost_sheetInner p t.fee t.live t.kind

#print axioms price_of_sheet

namespace FreshCut

open SignerLog (sub)

/-- The live facts and reached shared stops for the installed keyed trace. -/
structure ReachedEstimates (sk : SecretKey) {D : Finset Query} where
  gaps : ∀ m i, i < 2^25 → ∀ j h,
    (onTables (D := D) sk (treeF sk) (markF sk) m).live i h = some j →
    EntryGap sk (Top.root Top.scanFull sk) m (treeF sk) (markF sk) h ∧
    StepGap sk (Top.root Top.scanFull sk) m (treeF sk) (markF sk) h
  stages : ∀ m i, i < 2^25 → ∀ j h,
    (onTables (D := D) sk (treeF sk) (markF sk) m).live i h = some j →
    ∀ q : D, (q : Query) = scanQuery sub sk i ((m,h) : Sample D) →
    ∀ w, LiveWidth sk (Top.root Top.scanFull sk) m (treeF sk) (markF sk) i j h q w
  reached : ∀ m i, i < 2^25 → ∀ j, ReachedInputs (D := D) sk m (treeF sk) (markF sk) i j

def ReachedEstimates.live {D : Finset Query} {sk : SecretKey}
    (x : ReachedEstimates sk (D := D)) :
    LiveEstimates (D := D) sk (treeF sk) (markF sk) where
  entry m i hi j h hl := (x.gaps m i hi j h hl).1
  step m i hi j h hl := (x.gaps m i hi j h hl).2
  stages := x.stages
  shared m i hi j := shared_of_reached sk m (treeF sk) (markF sk) i j (x.reached m i hi j)

end FreshCut

theorem price_of_reached (done : images2752.Termination)
    (x : ∀ sk, FreshCut.ReachedEstimates sk (D := certificate_domain sk)) :
    ∀ sk : SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ) ^ 16 := by
  intro sk
  refine FreshCut.sign_price_of_live_estimates (D := certificate_domain sk) sk done ?_ ?_ (x sk).live
  · exact fun m _ h => Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, h⟩))
  · exact fun _ h => Finset.mem_union.mpr (.inl h)

#print axioms FreshCut.ReachedEstimates.live
#print axioms price_of_reached

end
end Alias29.U2752.LogCap.Price
