import RootCountBatch
import RootCountModel
namespace Short2755.Primary.RootGame.CountCert
open Windows RateAudit Finset FitsCert Distinct ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K]

def posterior (ν : Law K) (w : K → ℚ) (hw : ∀ k, 0 ≤ w k) (hm : 0 < ν.ev w) :
    Law K where
  wt k := ν.wt k * w k / ν.ev w
  pos k := div_nonneg (mul_nonneg (ν.pos k) (hw k)) hm.le
  unit := by rw [←sum_div]; exact div_self hm.ne'

theorem posteriorEv (ν : Law K) (w : K → ℚ) (hw : ∀ k, 0 ≤ w k) (hm : 0 < ν.ev w)
    (g : K → ℚ) : (posterior ν w hw hm).ev g = ν.ev (fun k => w k * g k) / ν.ev w := by
  simp only [Law.ev,posterior,div_mul_eq_mul_div,mul_assoc,sum_div]

structure Process (L : Layout J K) where
  step : K → (J → Choice → ℚ) → ℚ
  u : K → ℚ
  ok : ∀ k, 0 ≤ u k ∧ u k ≤ 1
  law : ∀ k f, step k f = u k * (L.draws k).ev (fun j => umean Choice (f j))

variable {L : Layout J K} (B : Process L) (r : Row)
def Prob (k : K) := B.u k ^ (2^40+r.cap)

def run (g : K × Sample J → ℚ) :=
  L.ν.ev fun k => batch (B.step k) (fun s => g (k,s)) (2^40+r.cap) (fun _ => 0) default

theorem weighted (g : K × Sample J → ℚ) :
    run B r g = L.ν.ev (fun k => Prob B r k *
      (FitsCert.after (L.draws k) k (2^40+r.cap) (fun _ => 0)).ev g) := by
  unfold run
  congr 1
  funext k
  rw [afterEv]
  exact batchStart (B.step k) (L.draws k) (B.u k) (B.law k) (fun s => g (k,s)) _

theorem probability :
    run B r (fun _ => 1) = L.ν.ev (Prob B r) := by
  rw [weighted]
  simp only [RootGame.const,mul_one]

theorem dominated (g : K × Sample J → ℚ) (hg : ∀ i, 0 ≤ g i) :
    run B r g ≤ (model L r).ev g := by
  rw [weighted,model,mixEv]
  apply RootGame.mono
  intro k
  apply mul_le_of_le_one_left
  · exact sum_nonneg fun i _ => mul_nonneg ((FitsCert.after _ _ _ _).pos i) (hg i)
  · exact pow_le_one₀ (B.ok k).1 (B.ok k).2

def updated (hm : 0 < L.ν.ev (Prob B r)) : Layout J K :=
  { L with ν := posterior L.ν (Prob B r) (fun k => pow_nonneg (B.ok k).1 _) hm }

theorem conditioned (hm : 0 < L.ν.ev (Prob B r)) (g : K × Sample J → ℚ) :
    run B r g / run B r (fun _ => 1) = (model (updated B r hm) r).ev g := by
  rw [probability,weighted,model,mixEv]
  exact (posteriorEv L.ν (Prob B r) (fun k => pow_nonneg (B.ok k).1 _) hm _).symm

variable (hr : r ∈ tightTable)
include hr

theorem unnormalized (g : ℚ → ℚ) (hz : g 0 = 0) (hg : ∀ v, 0 ≤ v → 0 ≤ g v) :
    run B r (fun i => ∑ j, g (score L j i)) ≤ RootInactive.both r g :=
  (dominated B r _ (fun i => sum_nonneg (fun j _ => hg _ (nonnegative L j i)))).trans
    (counts L r hr g hz hg)

theorem normalized (hm : 0 < L.ν.ev (Prob B r))
    (g : ℚ → ℚ) (hz : g 0 = 0) (hg : ∀ v, 0 ≤ v → 0 ≤ g v) :
    run B r (fun i => ∑ j, g (score L j i)) / run B r (fun _ => 1) ≤ RootInactive.both r g := by
  rw [conditioned B r hm]
  exact counts (updated B r hm) r hr g hz hg

#print axioms dominated
#print axioms conditioned
#print axioms unnormalized
#print axioms normalized
end
end Short2755.Primary.RootGame.CountCert
