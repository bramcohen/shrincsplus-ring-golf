import Uniform2754OrdinaryHistoryExchange
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000
variable {n : ℕ}

def pinCost (j : ℕ) (k : Fin 3) (v : Names n) :=
  avg fun a : Bucket n => Load.unitCap k *
    avg (fun r : Ticket => Masks.ind (pins j k a r v))

theorem sameCost (j : ℕ) (k : Fin 3) (s : Fin 3) (f g : Fin 3 ↪ Fin n) :
    pinCost j k (s,f) = pinCost j k (s,g) := by
  obtain ⟨e,u⟩ := align g f univ
  have he (i) : e (g i) = f i := u i (mem_univ i)
  have v (a : Bucket n) (r : Ticket) :
      pins j k (a ∘ e) r (s,g) ↔ pins j k a r (s,f) := by
    simp only [pins,fullPerm,FrameOf.marker,Event.tapes,Function.comp_apply,he]
  unfold pinCost avg
  apply congrArg (fun w : ℚ => w/Fintype.card (Bucket n))
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Ticket)) _ _ fun a => ?_
  change _ = Load.unitCap k * ((∑ r : Ticket, Masks.ind (pins j k (a ∘ e) r (s,g))) / _)
  simp_rw [v]

theorem fixedThree (j : ℕ) (k : Fin 3) (g : Fin 3 ↪ Fin n) :
    occurrenceCost (shape j 3) k n ≤
      (n.descFactorial 3:ℚ) * ∑ s : Fin 3,pinCost j k (s,g) := by
  apply (namedCost j k n).trans
  change (∑ v : Names n,pinCost j k v) ≤ _
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro s _
  apply le_of_eq
  apply Eq.trans (b:=∑ _ : Fin 3 ↪ Fin n,pinCost j k (s,g))
  · exact sum_congr rfl (fun f _ => sameCost j k s f g)
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]

#print axioms fixedThree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
