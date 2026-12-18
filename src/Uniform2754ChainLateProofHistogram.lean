import Uniform2754ChainLateProofFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths
variable {B : Type} [Fintype B] [DecidableEq B]

def freq (g : Fin n → B) (v : B) := (univ.filter (fun i => g i = v)).card

def bins (n : ℕ) (B : Type) [Fintype B] [DecidableEq B] :=
  (univ : Finset (Fin n → B)).image freq

def classSize (n : ℕ) (h : B → ℕ) :=
  ((univ : Finset (Fin n → B)).filter (fun g => freq g = h)).card

def wordSum (k : Fin 3) (n j : ℕ) (x : Ticket) (code : Ticket → ℕ → B)
    (P : (B → ℕ) → ℚ) :=
  ∑ h ∈ bins n B, (classSize n h : ℚ) *
    (P h * ∏ v, avg (wordMultiplicity k x j code v) ^ h v)

theorem groupedWords (k : Fin 3) (n j : ℕ) (x : Ticket) (code : Ticket → ℕ → B)
    (P : (B → ℕ) → ℚ) :
    avg (fun y : Bucket n => ∑ r ∈ Fintype.piFinset (fun i => choicesAt k x (y i) j),
      P (freq (fun i => code (y i) (r i)))) = wordSum k n j x code P := by
  rw [wordAverage k x j code (fun g : Fin n → B => P (freq g))]
  let F := fun (h : B → ℕ) => P h * ∏ v, avg (wordMultiplicity k x j code v) ^ h v
  change (∑ g : Fin n → B, F (freq g)) = _
  have maps (g : Fin n → B) (m : g ∈ univ) : freq g ∈ bins n B := mem_image_of_mem _ m
  rw [← sum_fiberwise_of_maps_to maps (fun g => F (freq g))]
  apply sum_congr rfl
  intro h _
  refine Eq.trans (b:=∑ _g ∈ (univ : Finset (Fin n → B)).filter (fun g => freq g = h), F h) ?_ ?_
  · apply sum_congr rfl
    intro g m
    exact congrArg F (mem_filter.mp m).2
  · rw [sum_const,nsmul_eq_mul]
    rfl

theorem histogramCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ freeEnds k x y j p,
      freeCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i)))) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x => wordSum k n j x (code x) (P x)) := by
  refine le_trans (localCensus k hn hj p) ?_
  unfold localBill
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  rw [← groupedWords]
  apply avgMono
  intro y
  exact le_trans (sum_le_sum (upper x y))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => nn x _))
#print axioms histogramCensus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
