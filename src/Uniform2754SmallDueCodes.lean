import Uniform2754SmallDueTen
import Uniform2754SmallDueEligible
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
local notation "E" => Cohorts.eligible 8 (Bands.Cohorts.Early.shape T)
variable {j : Fin n}

def feature (x : Code) : Data8
  | .count | .unused | .shared => 1
  | .young => x.2.1
  | .age => x.2.2.2
  | .kind k => if ((x.2.2.1:ℚ)/2048,x.2.2.2)=k then 1 else 0
def unpack (x : Code) : ℚ × Data8 × Data8 := (x.1,feature x,feature x)

theorem ageTwo (t : Fin n → Status) (j : Fin n) :
    (if j ∈ layer 8 2 (Early.shape t) then 1 else 0) = early8 (t j) := by
  simp only [layer,show 2 ≤ (8:ℕ) by decide,if_true,released,mem_filter,mem_univ,true_and,
    Early.shape,Function.comp_apply,early8,show 8-2=6 by decide]
  cases Early.gateAt (t j) with
  | released b i rad mark =>
    by_cases h : b=6
    · subst b;cases mark <;> simp
    simp [h] <;> try (split <;> simp_all)
  | _ => simp

theorem priceCode (u : ℕ) (d : Fin 4) (h : j ∈ E) :
    (fee8 T u j,unitStats d g r T j) = unpack (code d (g j)) := by
  obtain ⟨off,plain⟩ := eligibleStatus h
  have eq : T j = g j := by simp [afterwards,Status.after,plain,Choice.shape]
  have e : raw d g r T j = feature (code d (g j)) := by
    funext f
    cases f <;> simp only [raw,feature,code,eq,plain,true_and,if_true,ageTwo] <;> try (split <;> simp_all)
  rw [singleKey h,e,fee8,fee_eq,eq]
  rfl

private theorem smallAux {I V : Type} [DecidableEq I] [AddCommMonoid V]
    (w : I → ℚ) (z : I → V) (S : Finset I) (lookup : Code → ℚ × V)
    (cover : ∀ j ∈ S,∃ c ∈ ten,lookup c=(w j,z j)) :
    ∃ bs,Split w z S bs ∧ bs.length ≤ 10 := by
  classical
  obtain ⟨bs,hb,len⟩ := splitExists w z S
  have sub : S.image (fun i => (w i,z i)) ⊆ ten.toFinset.image lookup := by
    intro x hx
    obtain ⟨j,m,rfl⟩ := mem_image.mp hx
    obtain ⟨c,h,e⟩ := cover j m
    exact mem_image.mpr ⟨c,List.mem_toFinset.mpr h,e⟩
  exact ⟨bs,hb,len.trans ((card_le_card sub).trans
    (card_image_le.trans (show ten.toFinset.card ≤ 10 by decide +kernel)))⟩

theorem smallKeys (u : ℕ) (d : Fin 4) (h : Paired.History2754Arrival.domain 7 g) :
    ∃ bs : Histogram, Split (fee8 T u) (unitStats d g r T) E bs ∧ bs.length ≤ 10 := by
  refine smallAux (fee8 T u) (unitStats d g r T) E unpack ?_
  intro j m
  have off := (eligibleStatus m).1
  have plain := (eligibleStatus m).2
  have dark : (g j).live=false := by
    simpa [afterwards,Status.after,plain,Choice.shape] using off
  exact ⟨code d (g j),classified (h j) dark,(priceCode u d m).symm⟩
#print axioms smallKeys
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
