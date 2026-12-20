import Uniform2754IncompletePrefixRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {p : Fin q → Spot → ℚ}

theorem choiceCount (T : Finset (Fin q)) (s : Finset Spot) :
    (choices T s).card ≤ T.card.descFactorial s.card := by
  let f (a : ↥(choices T s)) : ↥s ↪ ↥T :=
    ⟨fun z => ⟨a.val z,(mem_filter.mp a.property).2 z⟩,
      fun _ _ e => a.val.injective (congrArg Subtype.val e)⟩
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (DFunLike.ext _ _ fun z =>
      congrArg Subtype.val (DFunLike.congr_fun e z))
  have le := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at le

def falling (n k : ℕ) : ℚ := (n.descFactorial k : ℚ) * (1/2048:ℚ)^k

theorem fallingBound (T : Finset (Fin q)) (s : Finset Spot)
    (price : ∀ i ∈ T, ∀ z ∈ s, p i z = 1/2048) :
    restrictedBill p T s ≤ falling T.card s.card := by
  have eq (a : ↥s ↪ Fin q) (ha : a ∈ choices T s) : fee p a = (1/2048:ℚ)^s.card := by
    unfold fee
    rw [prod_congr rfl (fun z _ => price (a z) ((mem_filter.mp ha).2 z) z.val z.property),
      prod_const,card_univ,Fintype.card_coe]
  rw [restrictedBill,sum_congr rfl eq,sum_const,nsmul_eq_mul,falling]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast choiceCount T s) (by positivity)

#print axioms fallingBound
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
