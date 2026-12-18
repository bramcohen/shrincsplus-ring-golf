import Uniform2754ChainRepairPhysicalLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open Paired Wide.Repair.Hybrid
variable {J : Type} {S : Fin n → Finset Seed}

theorem byShare (J : Type) (S : Fin n → Finset Seed) (U : Finset J)
    (P : (Fin n → Seed) → Prop) (Q : (Fin n → Seed) → Prop)
    (D : J → Fin n → Finset Seed) (W : J → ℚ) (nn : ∀ i∈U,0≤W i)
    (pay : ∀ x∈Fintype.piFinset S,P x →
      Pays (fun i => i∈U ∧ x∈Fintype.piFinset (D i) ∧ Q x) W) :
    (∑ x∈Fintype.piFinset S,Contacts.Masks.ind (P x)) ≤
      ∑ i∈U,W i * ∑ x∈Fintype.piFinset (D i),Contacts.Masks.ind (Q x) := by
  let layer := fun i x => if x∈Fintype.piFinset (D i) ∧ Q x then W i else 0
  have ne (i) (hi : i∈U) (x) : 0≤layer i x := by unfold layer;split;exact nn i hi;exact le_rfl
  refine le_trans (b:=(∑ x∈Fintype.piFinset S,∑ i∈U,layer i x)) (sum_le_sum ?_) ?_
  · intro x hx
    unfold Contacts.Masks.ind
    split
    · rename_i e
      obtain ⟨V,ok,b⟩ := pay x hx e
      have e1 : ∑ i∈V,W i = ∑ i∈V,layer i x := sum_congr rfl
        (fun i hi => by unfold layer;rw [if_pos (ok i hi).1.2])
      rw [e1] at b
      exact b.trans (sum_le_sum_of_subset_of_nonneg (fun i hi => (ok i hi).1.1)
        (fun i hi _ => ne i hi x))
    exact sum_nonneg (fun i hi => ne i hi x)
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  let V := (Fintype.piFinset S).filter fun x => x∈Fintype.piFinset (D i)
  calc
    _ = ∑ x∈V,W i * Contacts.Masks.ind (Q x) := by
      unfold V
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by
        unfold layer Contacts.Masks.ind
        by_cases e : x∈Fintype.piFinset (D i) <;> by_cases f : Q x <;> simp [e,f]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2)
      (fun x _ _ => mul_nonneg (nn i hi) (by unfold Contacts.Masks.ind;split <;> norm_num))


theorem shareAvg {A : Type} [Fintype A] (U : Finset J) (W : J → ℚ)
    (L : J → A → ℚ) :
    avg (fun a => ∑ j∈U,W j * L j a) = ∑ j∈U,W j * avg (L j) := by
  simp only [avg,←sum_div,←mul_sum,mul_div_assoc]
  rw [sum_comm]
  simp only [←mul_sum,sum_div,mul_div_assoc]

theorem byMean (S : Fin n → Finset Seed) (U : Finset J)
    (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape)
    (P : Ranks ↥T → Bonus n → (Fin n → Seed) → Prop)
    (D : J → Fin n → Finset Seed) (W : J → ℚ) (nn : ∀ i∈U,0≤W i)
    (pay : ∀ R b x,x∈Fintype.piFinset S → P R b x →
      Pays (fun i => i∈U ∧ x∈Fintype.piFinset (D i) ∧
        terminalTrial B T K (switchRanks T v R) t b.1 x b.2) W) :
    avg (fun R => avg (fun b => ∑ x∈Fintype.piFinset S,Contacts.Masks.ind (P R b x))) ≤
      ∑ j∈U,W j * avg (fun R => renewCount B (D j) T K (switchRanks T v R) t) := by
  rw [←shareAvg]
  apply avgMono;intro R
  unfold renewCount
  rw [←shareAvg]
  exact avgMono fun b => byShare J S U (P R b) _ D W nn (pay R b)

#print axioms byMean
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

