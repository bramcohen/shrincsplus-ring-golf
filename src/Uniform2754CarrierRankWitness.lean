import Uniform2754CarrierRankShape
import Uniform2754CarrierWordBound

/-! Every rank key in a mask fiber admits a representative on any
common fresh set of the right size disjoint from the centered set. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors PhysicalRanks Rolling CarrierSupply CarrierAccept
variable {n g q f : ℕ} {j : Fin 11} {M : Policies} {z : Lanes n} {p : Census}
  {σ : CarrierAccept.Shape} {m : Mask}
set_option maxHeartbeats 2500000

def rankKeys (g q f : ℕ) (j : Fin 11) (M : Policies) (z : Lanes n)
    (p : Census) (σ : CarrierAccept.Shape) (m : Mask) :=
  (fiber (strips g q f (4*j.val) M z p σ) m).image rankKey

def runWords (K B : Finset (Fin n)) (r : Fin n → Run) : RankWord :=
  (ribbon r K,ribbon r B)

theorem rank_witness {a : RankKey} (ha : a ∈ rankKeys g q f j M z p σ m) :
    let K := find z .centered
    K.card = σ.1 ∧ σ.2.2.1 ≤ σ.1 + σ.2.1 ∧
    (∃ A : Finset (Fin n), A.card = σ.2.1 ∧ Disjoint K A) ∧
    ∀ B : Finset (Fin n), B.card = σ.2.1 → Disjoint K B →
      ∃ r ∈ incomingRuns (K ∪ B) K, runs a = runWords K B r ∧
        a.2.2 ≤ Visits.runPrice j (K ∪ B) σ.2.2.1 m.toFinset r := by
  intro K
  obtain ⟨t,hfiber,rfl⟩ := mem_image.mp ha
  obtain ⟨ht,rfl⟩ := mem_filter.mp hfiber
  obtain ⟨b,⟨ok,_,sh⟩,rfl⟩ := mem_strips.mp ht
  subst σ
  let x := chart g (4*j.val) b
  have real : x.real g q f (4*j.val) M z := ⟨b,ok,rfl⟩
  have len := (mem_powersetCard.mp (fresh_size real)).2
  have dis : Disjoint K (x.new z) := by
    refine disjoint_left.mpr fun i hi hn => ?_
    exact Lane.noConfusion ((mem_filter.mp hi).2.symm.trans
      (mem_filter.mp (mem_inter.mp hn).1).2)
  obtain ⟨tr,start,ck,fin⟩ := available_runs ok
  refine ⟨ck,(chartLaw ok).1.1,⟨x.new z,len,dis⟩,?_⟩
  intro B cb db
  obtain ⟨r,hr,words,cost⟩ := body_move b.Y j tr (participants_eq real) start
    (len.trans cb.symm) dis db
  rw [fin] at cost
  exact ⟨r,hr,words,cost⟩

#print axioms rank_witness
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
