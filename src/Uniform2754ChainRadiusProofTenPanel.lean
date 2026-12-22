import Uniform2754ChainRadiusProofWide
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

variable {p : Paired.Pick (Fin n)}
local notation "F" => freeLabels g p

theorem eligibleFree (dom : Paired.History2754Arrival.domain 7 g) :
    F ∩ Cohorts.eligible 8 (Early.shape g) = F := by
  apply inter_eq_left.mpr
  intro j hj
  have idle := (mem_filter.mp hj).2.2
  have off : j ∉ Cohorts.live (Early.shape g) := by simp [Cohorts.live,Early.shape,idle]
  have no : j ∉ layer 8 1 (Early.shape g) := by
    intro e
    obtain ⟨i,k,m,h⟩ := (mem_filter.mp (show j ∈ released 7 (Early.shape g)
      from by simpa [layer] using e)).2
    have z := dom j
    cases x : g j with
    | pending | centered => simp [Early.shape,x,Early.gateAt] at h
    | released a b c e =>
      rw [x] at z
      have lt : a < 7 := z.1
      simp [Early.shape,x,Early.gateAt] at h
      split at h <;> omega
  by_cases a : j ∈ layer 8 2 (Early.shape g)
  · exact mem_union_left _ a
  by_cases b : j ∈ layer 8 3 (Early.shape g)
  · exact mem_union_right _ (mem_union_left _ b)
  exact mem_union_right _ (mem_union_right _ (by simp [Cohorts.old,a,b,no,off]))

def mass (freq : Code → ℕ) (v : Code → ℕ) := ∑ c ∈ ten.toFinset, freq c * v c

theorem histSum (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4) (v : Code → ℕ) :
    mass (pickFrequency d g p) v = ∑ j ∈ F,v (code d (g j)) := by
  have inc : ∀ j ∈ F, code d (g j) ∈ ten.toFinset := by
    intro j hj
    exact List.mem_toFinset.mpr (classified (dom j) (by simpa using (mem_filter.mp hj).2.2))
  rw [mass,←sum_fiberwise_of_maps_to inc (fun j => v (code d (g j)))]
  refine sum_congr rfl fun c _ => ?_
  unfold pickFrequency
  rw [eligibleFree dom,←smul_eq_mul,←sum_const]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

def kinds (freq : Code → ℕ) (k : ℚ × ℕ) :=
  mass freq (fun c => if ((c.2.2.1:ℚ)/2048,c.2.2.2) = k then 1 else 0)

theorem kindHist (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4) (k : ℚ × ℕ) :
    kinds (pickFrequency d g p) k =
      (univ.filter fun j : ↥(F) => ((unitsAt d (g j.val):ℚ)/2048,ageAt (g j.val))=k).card := by
  rw [kinds,histSum dom,card_eq_sum_ones,sum_filter]
  exact (Finset.sum_attach (F) (fun j => if ((unitsAt d (g j):ℚ)/2048,ageAt (g j))=k then 1 else (0:ℕ))).symm

def histProfile (n : ℕ) (d : Fin 4) (freq : Code → ℕ) (s μ : ℕ) :=
  compressed n d s μ (mass freq (fun _ => 1)) (mass freq (fun c => c.2.2.2)) (kinds freq)

theorem histEq (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4) (s μ : ℕ) :
    histProfile n d (pickFrequency d g p) s μ = profile d g p s μ := by
  rw [histProfile,histSum dom,histSum dom,funext (kindHist (p:=p) dom d)]
  simp only [sum_const,smul_eq_mul,mul_one]
  rfl

#print axioms histEq

def histTotal (n u : ℕ) (d : Fin 4) (m : Mask) (freq : Code → ℕ) (s μ : ℕ) :=
  ∑ v : Mask, binSum (catalogue freq) (fun x =>
    if x.1 .count < 26 then max 0 (evalPowers u 8 v 1 s (x.1 .count)
      (x.1 .young) (fun j => max 0 ((adjust (if μ=0 then 2 else 4)
      (histProfile n d freq s μ x.2 j)).bill n d m v (program n d)))) else 0)

theorem histTotalEq (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4)
    (m : Mask) (s μ u : ℕ) :
    histTotal n u d m (pickFrequency d g p) s μ = compTotal u d m g p s μ := by
  unfold histTotal compTotal compRow
  simp only [histEq dom]

def histQuote (n u : ℕ) (d : Fin 4) (freq : Code → ℕ) (incoming : Bool) : Stack :=
  fun m _ s =>
    let t := (Partial.due incoming d m).card*2
    let b := mass freq (fun _ => 1)
    if s+b ≤ n ∧ b+t ≤ n then
      max 0 ((range (t+1)).sup' (by simp) (histTotal n u d m freq s))
    else 0

theorem sizeEq (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4) :
    mass (pickFrequency d g p) (fun _ => 1) = (freeLabels g p).card := by
  rw [histSum dom]
  simp

theorem histQuoteEq (dom : Paired.History2754Arrival.domain 7 g) (d : Fin 4)
    (u : ℕ) (incoming : Bool) :
    histQuote n u d (pickFrequency d g p) incoming = supQuote u d g p incoming := by
  funext m t s
  have he := funext (fun μ => histTotalEq (p:=p) dom d m s μ u)
  simp only [histQuote,supQuote,he,sizeEq dom]

variable {incoming first : Bool}

open Paired.Duty in
theorem histPanel [Fact _root_.Uniform2754.WarmReplay] {w : Window} (lim : n ≤ 28) (h : Tagged 7 g w)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first
        (histQuote n (Event.width i) d (pickFrequency d g p) incoming) := by
  rw [histQuoteEq h.fit.ready]
  exact supPanel lim h hp

#print axioms histPanel

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
