import Uniform2754SmallDueApply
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
inductive Field where
  | count | young | unused | shared | age | kind (key : ℚ × ℕ)
abbrev Data8 := Field → ℕ

def raw (d : Fin 4) (g : Fin n → Status) (r : Fin n → Choice)
    (t : Fin n → Status) (i : Fin n) : Field → ℕ
  | .count => 1
  | .young => if i∈layer 8 2 (Bands.Cohorts.Early.shape t) then 1 else 0
  | .unused => 1
  | .shared => if r i = .plain .dark then 1 else 0
  | .age => ageAt (t i)
  | .kind k => if r i = .plain .dark ∧ ((unitsAt d (g i):ℚ)/2048, ageAt (t i)) = k then 1 else 0

def stats (d : Fin 4) (g : Fin n → Status) (r : Fin n → Choice)
    (t : Fin n → Status) (S : Finset (Fin n)) : Data8 :=
  ∑ i ∈ S, raw d g r t i

theorem statsAt (t : Fin n → Status) (S : Finset (Fin n)) (f : Field) :
    stats d g r t S f = ∑ i ∈ S, raw d g r t i f := by simp [stats,Finset.sum_apply]

theorem count_eq (t : Fin n → Status) (S : Finset (Fin n)) :
    stats d g r t S .count = S.card := by simp [statsAt,raw]

theorem young_eq (t : Fin n → Status) (S : Finset (Fin n)) :
    stats d g r t S .young = (S ∩ layer 8 2 (Bands.Cohorts.Early.shape t)).card := by
  rw [statsAt]
  simp only [raw,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1

theorem shared_stat (t : Fin n → Status) (S : Finset (Fin n)) :
    stats d g r t S .shared = (sharedSet r S).card := by
  simp [statsAt,raw,sharedSet]

theorem age_stat (t : Fin n → Status) (S : Finset (Fin n)) :
    stats d g r t S .age = ∑ i : ↥S, ageAt (t i.val) := by
  rw [statsAt]
  exact (Finset.sum_attach S (fun i => ageAt (t i))).symm

theorem kind_stat (t : Fin n → Status) (S : Finset (Fin n)) (k : ℚ × ℕ) :
    stats d g r t S (.kind k) =
    (univ.filter fun i : ↥(sharedSet r S) =>
       ((unitsAt d (g i.val):ℚ)/2048,ageAt (t i.val))=k).card := by
  have e := Finset.sum_attach (sharedSet r S) (fun i =>
    if ((unitsAt d (g i):ℚ)/2048,ageAt (t i))=k then 1 else (0:ℕ))
  rw [statsAt,card_eq_sum_ones,sum_filter]
  change _ = ∑ i ∈ (sharedSet r S).attach, _
  rw [e]
  unfold sharedSet
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by simp only [raw,ite_and]

#print axioms kind_stat
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
