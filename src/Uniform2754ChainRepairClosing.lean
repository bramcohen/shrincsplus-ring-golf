import Uniform2754ChainRepairOutside
import Uniform2754ChainRepairRerank
import Uniform2754ChainRepairWindowed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
theorem tune {I X J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    (S : Finset X) (P : J → X → (I → J) → Prop) :
    avg (fun b : J × (I → J) => ∑ x∈S,Masks.ind (P b.1 x b.2)) =
      (∑ b : J,((((S ×ˢ (univ:Finset (I → J))).filter fun z => P b z.1 z.2).card):ℚ))/
        ((Fintype.card J:ℚ)^(Fintype.card I+1)) := by
  rw [avg,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,Nat.cast_mul,Nat.cast_pow,
    pow_succ']
  congr 1
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  calc
    _ = ∑ z∈S ×ˢ (univ : Finset (I → J)),Masks.ind (P b z.1 z.2) := by rw [sum_product]
    _ = _ := by simp only [Masks.ind,sum_boole]

theorem separate {I : Type} [DecidableEq I] [Fintype I] {T : Finset I}
    (P Q : Aux → ℕ) (m : ℕ) (s : ℚ)
    (h : ∀ j,P j ≤ Q j * m * Fintype.card Aux ^ Fintype.card ↥(Tᶜ))
    (u : (∑ j,(Q j:ℚ)) ≤ (1020:ℚ)^(Fintype.card ↥T+1)*s) :
    (∑ j,(P j:ℚ))/(Fintype.card Aux:ℚ)^(Fintype.card I+1) ≤ m*s := by
  have e : Fintype.card I+1=Fintype.card ↥T+1+Fintype.card ↥(Tᶜ) := by
    simpa only [Fintype.card_coe] using (show Fintype.card I+1=T.card+1+Tᶜ.card by
      have := card_add_card_compl T
      omega)
  rw [e,pow_add,PhysicalRanks.cardColumn,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  refine le_trans (sum_le_sum fun j _ => Nat.cast_le.mpr (h j)) ?_
  simp only [Nat.cast_mul,Nat.cast_pow,PhysicalRanks.cardColumn,Nat.cast_ofNat,←sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg m)) (by positivity)) ?_
  exact le_of_eq (by ring)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paired
def orient (T K : Finset (Fin n)) : ↥T → Status :=
  fun i => if i.val∈K then .centered else .pending

def renewCount (B : ℕ) (S : Fin n → Finset Seed) (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape) :=
  avg (fun b : Bonus n => ∑ x ∈ Fintype.piFinset S, Masks.ind
      (terminalTrial B T K v t b.1 x b.2))

theorem closing {S : Fin n → Finset Seed} {T K : Finset (Fin n)} {v : DrawRanks n} {t : Tape}
    (h : B≤44) {W : ↥T → Bool → ℚ}
    (u : ∀ j,Flex.Input play (goal B t) (selectedSeeds (goal B t) S T K j) (orient T K j) (W j)) :
    ∃ A : Finset (Reentry.Partial.Whole ↥T), (∀ r∈A,Post.full (goal B t) (ordinaryRanks v T) (orient T K) r) ∧
    renewCount B S T K v t ≤ ((∏ i : ↥(Tᶜ),(S i.val).card):ℕ) * ∑ r∈A,Flex.pay W (tag8 r) := by
  obtain ⟨A,m,k⟩ := Post.allBill u (ordinaryRanks v T)
  refine ⟨A,m,?_⟩
  unfold renewCount
  rw [tune (Fintype.piFinset S) (terminalTrial B T K v t)]
  exact separate (T:=T) (fun b => (localTrials S B T K v t b).card)
    (fun b => (Post.space play (goal B t) (selectedSeeds (goal B t) S T K) (ordinaryRanks v T) b).card)
    _ _ (fun _ => localBound h) k
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
