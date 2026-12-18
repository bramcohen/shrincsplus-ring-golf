import RootCountTilt
import RootCountLoop
import RootFitsRetry
namespace Short2755.Primary.RootGame.CountCert
open Windows RateAudit Finset FitsCert Distinct ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option exponentiation.threshold 5000

attribute [local irreducible] Offer.pick Offer.failed Scan.gate acceptSplit
theorem clean_empty (a : Bad) : clean a {} := fun _ _ => ⟨rfl,rfl⟩

def play (F : Frozen) (f : P → Choice → ℚ) (n : ℕ) :=
  Loop.play (Offer.pick F) acceptSplit (Offer.failed F) {} (received f) n

theorem chargeEq {S A D L X : Type} (get : S → D → Option A) (e : A ≃ L × X)
    (s : S) (f : L → X → ℚ) :
    Loop.now get e s f = fun d => FitsCert.charge (fun u => f (e u).1 (e u).2) (get s d) := by
  funext d
  unfold Loop.now
  cases get s d <;> rfl

theorem now_eq (F : Frozen) (s : Offer.State) (f : P → Choice → ℚ) :
    Loop.now (Offer.pick F) acceptSplit s (received f) = now F s f :=
  chargeEq (Offer.pick F) acceptSplit s (received f)

theorem play_unit (F : Frozen) (n : ℕ) :
    0 ≤ play F unitPay n ∧ play F unitPay n ≤ 1 :=
  Loop.play_unit (Offer.pick F) acceptSplit (Offer.failed F) {} n

theorem retry {F : Frozen} {a : Bad} (o : Ordinary F a) (f : P → Choice → ℚ) (n : ℕ) :
    play F f n = play F unitPay n * FitsCert.target a f := by
  refine Loop.retry (Offer.pick F) acceptSplit (Offer.failed F) (clean a)
    (fun _ h d => FitsCert.safe o h d) (received f) (received unitPay) (FitsCert.target a f)
    ?_ {} (clean_empty a) n
  intro s hs
  rw [now_eq,now_eq]
  exact FitsCert.step o hs f

theorem success {F : Frozen} {a : Bad} (o : Ordinary F a) (n : ℕ) :
    0 < play F unitPay (n+1) := by
  apply Loop.success (Offer.pick F) acceptSplit (Offer.failed F) {} n
  rw [show (fun (_ : Location) (_ : Draw) => (1:ℚ)) = received unitPay by rfl, now_eq]
  have e := nowEq o (clean_empty a) unitPay
  rw [funext e]
  simp only [show ({} : Offer.State).rej ≤ 25 by decide,if_true,gated,unitTarget,mul_one]
  have ha : 0 < Alt131.acc := by decide +kernel
  have hz : 0 < Z := by decide +kernel
  have hw := (show 0 < Zm by decide +kernel).trans_le (liveMass a).1
  exact mul_pos ha (div_pos (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr hz))

variable {K : Type} [Fintype K]
variable (ν : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
def scans : Process (layout ν a) where
  step k f := play (F k) f (2^26)
  u k := play (F k) unitPay (2^26)
  ok k := play_unit (F k) (2^26)
  law k f := retry (o k) f (2^26)

theorem positive (r : Row) :
    0 < (layout ν a).ν.ev (Prob (scans ν a F o) r) := by
  have hs (k : K) : 0 < (scans ν a F o).u k := by
    exact success (o k) 67108863
  have ex : ∃ k, 0 < ν.wt k := by
    by_contra! h
    have e := sum_nonpos (s:=univ) (fun k _ => h k)
    rw [ν.unit] at e
    norm_num at e
  obtain ⟨k,hk⟩ := ex
  exact sum_pos' (fun i _ => mul_nonneg (ν.pos i) (pow_nonneg (hs i).le _))
    ⟨k,mem_univ _,mul_pos hk (pow_pos (hs k) _)⟩

theorem onSuccess (r : Row) (g : K × Sample P → ℚ) :
    run (scans ν a F o) r g / run (scans ν a F o) r (fun _ => 1) =
      (model (updated (scans ν a F o) r (positive ν a F o r)) r).ev g :=
  conditioned (scans ν a F o) r (positive ν a F o r) g

theorem scanCounts (r : Row) (hr : r ∈ tightTable)
    (g : ℚ → ℚ) (hz : g 0 = 0) (hg : ∀ v, 0 ≤ v → 0 ≤ g v) :
    let c := run (scans ν a F o) r (fun i => ∑ j, g (score (layout ν a) j i))
    c ≤ RootInactive.both r g ∧
      c / run (scans ν a F o) r (fun _ => 1) ≤ RootInactive.both r g :=
  ⟨unnormalized (scans ν a F o) r hr g hz hg, normalized (scans ν a F o) r hr (positive ν a F o r) g hz hg⟩

#print axioms positive
#print axioms onSuccess
#print axioms scanCounts
end
end Short2755.Primary.RootGame.CountCert
