import Uniform2754ChainLateProofDpSeed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

def binMean (n : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (n+1), (n.choose i : ℚ) *
    ((1 / (Event.width k : ℚ)) ^ i * (1 - 1 / (Event.width k : ℚ)) ^ (n-i) * f i)

theorem roots_cover {K : Type} (hj : j < 44)
    (nodes : ℕ → K → Finset (Sample n j)) (cap : ℕ → K → ℚ)
    (carry : ℕ → K → Sample n j → ℚ) (one : ∀ t b d, 1 ≤ carry t b d)
    (endAt : ∀ b d, carry (j+1) b d = 1)
    (leaf : ∀ b, (∑ d ∈ nodes (j+1) b, atomMass d) ≤ cap (j+1) b)
    (step : ∀ t < j+1, ∀ b, ∃ B : Finset (K × ℚ),
      (∀ c ∈ B, 0 ≤ c.2) ∧
      (∀ d ∈ nodes t b, ∃ c ∈ B, d ∈ nodes (t+1) c.1 ∧
        sampleFee k t d * carry t b d ≤ c.2 * carry (t+1) c.1 d) ∧
      (∑ c ∈ B, c.2 * cap (t+1) c.1) ≤ cap t b)
    (root : Seed n → K) (f : ℕ → ℚ) (nn : ∀ i, 0 ≤ f i)
    (start : ∀ d ∈ samples k p n j, d ∈ nodes 0 (root (seedOf k d.1 d.2.1)))
    (init : ∀ s, cap 0 (root s) =
      boxMass (seedCell k j s).target (seedCell k j s).lane * f s.2.card) :
    avg (fun x => avg (fun y : Bucket n => payments k p j x y)) ≤ binMean k n f := by
  let : DecidableEq K := Classical.typeDecidableEq _
  let B := (samples k p n j).image (fun d => seedOf k d.1 d.2.1)
  have h (d : Sample n j) (hd : d ∈ samples k p n j) :
      ∃ b ∈ B.image root, d ∈ nodes 0 b :=
    ⟨_,mem_image_of_mem root (mem_image_of_mem _ hd),start d hd⟩
  refine (sample_cover k p hj nodes cap carry one endAt leaf step (B.image root) h).trans ?_
  refine le_trans ?_ (seed_sum k j B f nn)
  simp_rw [←init]
  have nn0 (s : Seed n) : 0 ≤ cap 0 (root s) := by
    rw [init]
    unfold boxMass
    exact mul_nonneg (mul_nonneg (probNN _) (prod_nonneg fun i _ => probNN _)) (nn _)
  have pay := sum_cover (B.image root) B (fun s => {root s}) (cap 0)
    (fun s _ => cap 0 (root s)) (fun s _ _ _ => nn0 s) (by
      intro b hb
      obtain ⟨s,m,rfl⟩ := mem_image.mp hb
      exact ⟨s,m,mem_singleton_self _,le_rfl⟩)
  simpa only [sum_singleton] using pay

#print axioms roots_cover
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
