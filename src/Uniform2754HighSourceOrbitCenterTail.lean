import Uniform2754HighSourceOrbitReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable (k : Fin 3) (y : Ticket) (n m : ℕ)
def many (b : Bucket n) := m≤(survivors (survivor k y) b).card
def centerTail (n m : ℕ) : ℚ := n.choose m * (1/2048:ℚ)^m
theorem tooMany : probability (many k y n m) ≤ centerTail n m := by
  have site : probability (survivor k y) ≤ 1/2048 :=
    earlyPoint k 8 (by fin_cases k <;> decide) (by decide) ((Event.path k y).site 8)
  let P := fun S : Finset (Fin n) => fun b : Bucket n => S ⊆ survivors (survivor k y) b
  refine le_trans (bucketUnion _ (univ.powersetCard m) P (fun _ => (1/2048:ℚ)^m) ?_ ?_) ?_
  · intro b h
    obtain ⟨S,hm⟩ := Finset.card_pos.mp (show 0 < ((survivors (survivor k y) b).powersetCard m).card by rw [card_powersetCard];exact Nat.choose_pos h)
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hm
    exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,sub⟩
  · intro S h
    have q := prescribed univ S (subset_univ S) (fun _ => survivor k y)
    change probability (P S)=(∏ _ ∈ S, probability (survivor k y)) at q
    rw [q,prod_const,(mem_powersetCard.mp h).2]
    exact pow_le_pow_left₀ (probNN _) site _
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  exact le_rfl

variable (i : ℕ) (s : Shape)
def charged (x : Bucket 3) := history (fun j => prep (base s k y i) (realSeat j)) x
theorem chargedMass : probability (charged k y i s)=prior (base s k y i) := by
  unfold charged
  rw [historyProb,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Finset.univ_eq_empty,prod_empty,mul_one,←mul_assoc]
  rfl

def spill (x : Bucket 3) (b : Bucket n) :=
  Masks.ind (charged k y i s x)*Masks.ind (many k y (n-3) m (orbitLeftover b))
theorem spillCost (early : i<8) :
    2 * avg (fun x => avg (spill k y n m i s x)) ≤ ((1:ℚ)/2048)^3 * centerTail (n-3) m := by
  have eq (x : Bucket 3) : avg (spill k y n m i s x)=
      probability (many k y (n-3) m)*Masks.ind (charged k y i s x) := by
    unfold spill probability
    rw [avgMultiple,restAverage n (fun r => Masks.ind (many k y (n-3) m r)),mul_comm]
  simp_rw [eq,avgMultiple]
  change 2*(probability (many k y (n-3) m)*probability (charged k y i s)) ≤ _
  rw [chargedMass,mul_comm (probability _),←mul_assoc]
  have z := initialMass s k i y early
  rw [markerRate k i early] at z
  exact mul_le_mul z (tooMany k y (n-3) m) (probNN _) (by positivity)
#print axioms spillCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
