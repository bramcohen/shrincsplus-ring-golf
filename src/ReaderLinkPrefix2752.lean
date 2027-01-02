import ReaderLinkCached2752

/-! ReaderLinkPrefix2752. -/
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

open OracleComp Uniform2754.Compiler
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.PM (Tab)
namespace Exposure
variable {D : Finset Query} {sz : Sizes}

theorem enlarge (R : Records) {read read' : Fin N → Query → BitVec 256 → Prop}
    (le : ∀ i q v, read i q v → read' i q v) (bad : R.Exception read) :
    R.Exception read' := by
  rcases bad with ⟨i,q,a,ri,hit⟩ | ⟨i,j,p,a,b,y,ri,rj,rest⟩ |
      ⟨i,j,k,p,a,b,c,ri,rj,rk,rest⟩
  · exact .inl ⟨i,q,a,le _ _ _ ri,hit⟩
  · exact .inr (.inl ⟨i,j,p,a,b,y,le _ _ _ ri,le _ _ _ rj,rest⟩)
  · exact .inr (.inr ⟨i,j,k,p,a,b,c,le _ _ _ ri,le _ _ _ rj,le _ _ _ rk,rest⟩)

variable {K : Type} (pg : Programs sz) (sk : SecretKey)
    (p : Service sz K) (t : Raw sz Bool) (f : Tab D) (U : Finset Query)

def realCell (j : ℕ) := address D (real pg sk (extend D ∅ f) p t j).1

def prefixRead (i : Fin N) (q : Query) (v : BitVec 256) :=
  q ∈ hidden D U ∧
  (∀ j < i.val, prepared pg sk f U (real pg sk (extend D ∅ f) p t j).1) ∧
  ∃ c : Cells D, realCell pg sk p t f i.val = some c ∧
    (∀ j < i.val, realCell pg sk p t f j ≠ some c) ∧ c.val = q ∧ f c = v

theorem prefix_read (i : Fin N) (q : Query) (v : BitVec 256)
    (hit : prefixRead pg sk p t f U i q v) :
    q ∈ hidden D U ∧
    (sessionScan (cachedReply pg sk (extend D ∅ (mask U f))) t D N).trace.read f i q v := by
  obtain ⟨mem,ready,c,ask,early,cq,cv⟩ := hit
  let A := sessionScan (cachedReply pg sk (extend D ∅ (mask U f))) t D N
  have eq (j : Fin N) (hj : j ≤ i) : A.ask f j = realCell pg sk p t f j.val := by
    exact congrArg (address D) (cached_real pg sk p t f U j.val fun k hk =>
      ready k (lt_of_lt_of_le hk (show j.val ≤ i.val from hj)))
  refine ⟨mem,c,(A.first_iff f i c).mpr ⟨(eq i le_rfl).trans ask,?_⟩,cq,cv⟩
  exact fun j hj he => early j.val hj ((eq j hj.le).symm.trans he)

#print axioms enlarge
#print axioms prefix_read
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
