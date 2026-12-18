import Uniform2754ChainHistoryGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths _root_.Alias29.Transform
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]

theorem quietRow (b i : ℕ) (P : Finset H) (r : H → Run) (z : H → Fin (radix b))
    (V : ℕ → ℚ) (off : ∀ j ∉ P, r j = .dark) :
    row b r z i V = row b (fun j : ↥P => r j.val) (fun j => z j.val) i V := by
  have ar : arrivals r = arrivals (fun j : ↥P => r j.val) := by
    simp only [arrivals,card_filter]
    rw [←Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ P)]
    have q : (∑ j : {j // j ∉ P}, if (r j.val).toll=1 then 1 else (0:ℕ)) = 0 := by
      apply sum_eq_zero; intro j _
      rw [off j.val j.property]; rfl
    rw [q,add_zero]
    congr 2;exact Subsingleton.elim _ _
  have ex (f : Run → Prop) (h : ¬ f .dark) :
      (∃ j, f (r j)) ↔ ∃ j : ↥P, f (r j.val) := by
    refine ⟨?_,fun ⟨j,k⟩ => ⟨j.val,k⟩⟩
    rintro ⟨j,k⟩
    by_cases m : j ∈ P
    · exact ⟨⟨j,m⟩,k⟩
    rw [off j m] at k; contradiction
  have oc (d) : occupied r d ↔ occupied (fun j : ↥P => r j.val) d :=
    ex (fun x => (x.atSlot d).central=true) (by simp [Run.atSlot];rfl)
  have re : retained r ↔ retained (fun j : ↥P => r j.val) := by
    simp only [retained,oc,ex (fun x => (x.atSlot 3).live=true) (by decide)]
  have ou : Frame.outcome b r z = Frame.outcome b (fun j : ↥P => r j.val) (fun j => z j.val) := by
    unfold Frame.outcome
    apply congrArg
    refine le_antisymm ?_ ?_
    · rw [Dep.max_le]
      intro j
      by_cases h : j ∈ P
      · exact (Dep.max_le (fun x : ↥P => offerAt b ((r x.val).atom 2)) (fun x => z x.val) _).mp
          le_rfl ⟨j,h⟩
      have eq : offerAt b ((r j).atom 2) (z j) = 0 := by
        funext x
        simp [off j h,Run.atom,offerAt,Paths.select,show 4 ≠ x.val by omega]
      rw [eq]
      exact fun _ => Nat.zero_le _
    rw [Dep.max_le]
    intro j
    exact (Dep.max_le (fun x => offerAt b ((r x).atom 2)) z _).mp le_rfl j.val
  simp only [row,ar,re,ou]

theorem quietAverage (b i : ℕ) (P : Finset H) (r : H → Run)
    (V : ℕ → ℚ) (off : ∀ j ∉ P, r j = .dark) :
    (∑ z, row b r z i V) / (radix b:ℚ)^Fintype.card H =
    (∑ z, row b (fun j : ↥P => r j.val) z i V) / (radix b:ℚ)^P.card := by
  let N := {j // j ∉ P}
  let E := Equiv.piEquivPiSubtypeProd (fun j => j ∈ P) (fun _ => Fin (radix b))
  have forget (F : (↥P → Fin (radix b)) → ℚ) :
      (∑ z : H → Fin (radix b), F (fun j => z j.val)) =
      (radix b:ℚ)^Fintype.card N * ∑ y, F y := by
    rw [← E.symm.sum_comp (fun z => F (fun j => z j.val)),Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro y _
    have e (x : N → Fin (radix b)) :
        (fun j : ↥P => E.symm (y,x) j.val) = y :=
      congrArg Prod.fst (E.apply_symm_apply (y,x))
    simp only [e,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    rfl
  have card : Fintype.card H = Fintype.card N + P.card := by
    rw [add_comm,← Fintype.card_coe,← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun j => j ∈ P)).symm
  simp_rw [quietRow b i P r _ V off]
  rw [forget (fun z => row b (fun j : ↥P => r j.val) z i V),card,pow_add]
  apply mul_div_mul_left
  have h : 0 < radix b := by unfold radix; split_ifs <;> decide
  positivity

#print axioms quietAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
