import Alias29PinAllFinite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
def finalMean (w : Path) (a : H → Path) (R : Ranks H) :=
  avg (fun c => avg (fun b => Masks.ind (finalEight w a R b c)))
theorem pairSum (S : H → Finset X) (f : (H → X × Column) → ℚ) :
    (∑ x ∈ Fintype.piFinset S, ∑ c : H → Column, f (fun j => (x j,c j))) =
      ∑ a ∈ Fintype.piFinset (fun j => S j ×ˢ (univ : Finset Column)), f a := by
  rw [←sum_product']
  refine sum_bij (fun v _ j => (v.1 j,v.2 j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    exact Fintype.mem_piFinset.mpr (fun j => mem_product.mpr
      ⟨Fintype.mem_piFinset.mp (mem_product.mp hv).1 j,mem_univ _⟩)
  · intro v _ z _ eq
    exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun eq j))
      (funext fun j => congrArg Prod.snd (congrFun eq j))
  intro a ha
  exact ⟨(fun j => (a j).1, fun j => (a j).2),mem_product.mpr ⟨Fintype.mem_piFinset.mpr
    (fun j => (mem_product.mp (Fintype.mem_piFinset.mp ha j)).1),mem_univ _⟩,rfl⟩
theorem finalAverage (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j)) (R : Ranks H) :
    ∃ A : Finset (Whole H), (∀ t ∈ A, t.possible w R g) ∧
    (∑ a ∈ Fintype.piFinset S, finalMean w (p ∘ a) R) ≤ (∏ j, M j)*∑ t ∈ A, t.bill u g := by
  obtain ⟨A,v,k⟩ := allBill hu hw old R
  refine ⟨A,v,?_⟩
  simp only [finalMean,avg,←sum_div,Fintype.card_fun,cardColumn,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_div,show (1020:ℚ) * 1020^Fintype.card H=1020^(Fintype.card H+1)
    by rw [pow_succ,mul_comm],div_le_iff₀ (by positivity)]
  rw [mul_right_comm] at k
  refine le_trans (le_of_eq ?_) k
  let f := fun a : H → X × Column => ∑ b, Masks.ind
    (finalEight w (fun j => p (a j).1) R b (fun j => (a j).2))
  refine (pairSum S f).trans ?_
  unfold f
  rw [sum_comm]
  simp only [finalSpace,Masks.ind,sum_boole]
#print axioms finalAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
