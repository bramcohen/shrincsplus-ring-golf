import Alias29SearchSound

namespace Alias29.SearchCost
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
noncomputable section

/-- Top search fee at both rates, for any implementation satisfying the
two deterministic cost bounds on a uniform table of random functions. -/
theorem top_cost {i : ℕ} (hi : i < 8) (top : index i = 3)
    (Q : Orc Node Ans (tr (index i)) → ℕ)
    (good : ∀ o, Goodn merkleNodeOf rsd (tr (index i)) o →
      Q o ≤ lzy merkleNodeOf rsd (tr (index i)) 1 o)
    (cap : ∀ o, Q o ≤ total i) :
    𝔼 o, z i ^ Q o ≤ (sr i : ℝ)/10^10 * z i ^ count i := by
  have e := lazy_failure (index i) (by omega)
  rw [quant,if_pos top] at e
  refine paid_search (i:=i) hi (p:=pr (fun o : Orc Node Ans (tr (index i)) =>
    ¬ Goodn merkleNodeOf rsd (tr (index i)) o)) ?_ ?_
  · rw [if_pos top]
    push_cast at e
    exact e.trans (add_le_add_left (by norm_num) _)
  · intro R t
    exact (total_moment merkleNodeOf rsd (z i) (z_band i).1 _ _ Q good cap).trans
      (add_le_add_left (top_sound t hi top) _)

abbrev Space (s : Shp) := Orc Node Ans s × (Inp Node s → Ans)

theorem joint_cost {i : ℕ} (hi : i < 7) (nt : i ≠ 3) {A : Ans → Bool}
    (ha : Hit i A) (Q : Space (tr i) → ℕ)
    (good : ∀ p, Goodn merkleNodeOf rsd (tr i) p.1 →
      Q p ≤ lzyU merkleNodeOf rsd A (tr i) p)
    (cap : ∀ p, Q p ≤ total i) :
    𝔼 p, z i ^ Q p ≤ (sr i : ℝ)/10^10 * z i ^ count i := by
  classical
  have ii : index i = i := by unfold index;rw [if_neg (by omega)]
  refine paid_search (i:=i) (by omega) (p:=pr (fun p : Space (tr i) =>
    ¬ Goodn merkleNodeOf rsd (tr i) p.1)) ?_ ?_
  · rw [ii,if_neg nt,pr_fst (fun o => ¬ Goodn merkleNodeOf rsd (tr i) o)]
    have e := lazy_failure i hi
    rw [quant,if_neg nt] at e
    unfold rare
    push_cast
    exact e
  · intro R t
    refine le_trans ?_ (add_le_add_left (joint_sound t hi nt ha)
      (pr (fun p : Space (tr i) => ¬ Goodn merkleNodeOf rsd (tr i) p.1) * z i ^ total i))
    rw [MoU,pr,expect_mul,← expect_add_distrib]
    refine ex_le_ex fun o => ?_
    by_cases g : Goodn merkleNodeOf rsd (tr i) o.1
    · simp only [g,if_true,not_true,if_false,zero_mul,add_zero]
      exact pow_le_pow_right₀ (z_band i).1 (good o g)
    · simp only [g,if_false,not_false_iff,if_true,one_mul,zero_add]
      exact pow_le_pow_right₀ (z_band i).1 (cap o)

/-- Realize the exact numerator by a gate on the low 144 bits.
Any equal-size set of accepted answers has the same one-search bound. -/
def interval (i : ℕ) (v : Ans) : Bool :=
  decide (v.toNat % 2^144 < Alt131.KH * Alt131.NS (layer i))

theorem interval_hit (i : ℕ) (hi : i < 7) : Hit i (interval i) := by
  let B := Alt131.KH * Alt131.NS (layer i)
  have hB : B ≤ 2^144 := (show ∀ j < 7, Alt131.KH * Alt131.NS (layer j) ≤ 2^144 by decide +kernel) i hi
  let R := Fin (2^144)
  let vals : Finset R := univ.filter (fun x => x.val < B)
  have hv : vals.card = B := by
    have hs : vals = univ.image (Fin.castLE hB) := by
      ext x
      simp only [vals,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro hx;exact ⟨⟨x.val,hx⟩,rfl⟩
      · rintro ⟨x,rfl⟩; exact x.isLt
    rw [hs,card_image_of_injective _ (Fin.castLE_injective hB),card_univ,Fintype.card_fin]
  let e : Fin (2^112) × R ≃ Ans :=
    (finProdFinEquiv.trans (finCongr (show 2^112*2^144 = (2:ℕ)^256 by decide))).trans
      BitVec.equivFin.symm.toEquiv
  have hc : #{v : Ans | interval i v} = #(univ (α:=Fin (2^112)) ×ˢ vals) := by
    refine (card_equiv e fun x => ?_).symm
    have hn : (e x).toNat = x.2.val + 2^144*x.1.val := rfl
    simp only [mem_product,mem_univ,mem_filter,vals,interval,hn,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt x.2.isLt,decide_eq_true_eq,true_and,B]
  rw [Hit,Fintype.expect_eq_sum_div_card,Finset.sum_boole,hc,card_product,card_univ,
    Fintype.card_fin,hv,card_ans,Tt]
  unfold B
  push_cast
  ring
#print axioms top_cost
#print axioms joint_cost
#print axioms interval_hit
end
end Alias29.SearchCost
