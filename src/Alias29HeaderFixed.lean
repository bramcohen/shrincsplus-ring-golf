import Alias29HeaderPhysical
namespace Alias29.Header.Price
open Finset
noncomputable section
variable {q u : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : Stream q} {d : Draw Ω}
attribute [local irreducible] alive hit expU price
set_option maxHeartbeats 900000

def perPattern (q u h e a : ℕ) : ℝ :=
  (q.descFactorial (h+e):ℝ) * (1/2048:ℝ)^(h+e) * ((price q u h e a:ℝ)/2^200)

theorem fixed (law : Law s d u) (hu : u ∣ R) (hu' : 0 < u)
    (hq : 0 < q) (hq' : q ≤ 78)
    (hc : (alive s 5).card + 2*interiors s + ends s = 32)
    (S : Finset (Fin q → Ω)) (a : ℕ)
    (hs : ∀ v ∈ S, ∃ s', aligned s d s' v) :
    (∑ v ∈ S, iid d.p v) ≤ perPattern q u (interiors s) (ends s) a := by
  let Z := fun c : witnessKeys s => specified s d c.val
  have hcard : Fintype.card (witnessKeys s) = interiors s + ends s := by
    rw [Fintype.card_coe,active_count]
  have hm : ∏ c, mass d.p (Z c) ≤ (1/2048:ℝ)^(interiors s+ends s) := by
    rw [← hcard,← card_univ,← prod_const]
    refine prod_le_prod (fun _ _ => sum_nonneg (fun i _ => law.pos i)) ?_
    intro c _
    have hx := mem_range.mp (mem_filter.mp c.property).1
    exact law.posKey 4 (by decide) (by decide) c.val (by omega)
  have main (H : Ω → ℝ) (hn : ∀ i, 0 ≤ H i) (y : ℝ) (hy : 0 < y)
      (h : ∀ v ∈ S, ∃ f : (witnessKeys s) ↪ Fin q,
        (∀ c, v (f c) ∈ Z c) ∧ y ≤ ∏ i ∈ univ \ used f, H (v i))
      (h0 : (∑ i, d.p i*H i)^(q-(interiors s + ends s))/y ≤
        (price q u (interiors s) (ends s) a:ℝ)/2^200) :
      (∑ v ∈ S, iid d.p v) ≤ perPattern q u (interiors s) (ends s) a := by
    have hz := assign_union d.p law.pos S Z H hn y hy.le h
    rw [hcard,← mul_assoc,← le_div_iff₀ hy,mul_div_assoc] at hz
    refine hz.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) h0 ?_ ?_)
    · exact div_nonneg (pow_nonneg (sum_nonneg (fun i _ =>
        mul_nonneg (law.pos i) (hn i))) _) hy.le
    · positivity
  have hp (v : Fin q → Ω) (hv : v ∈ S) := pick (Classical.choose_spec (hs v hv)) a hq hq' hc
  by_cases hn : S.Nonempty
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨f,_⟩ := hp v hv
    have he := Fintype.card_le_of_embedding f
    rw [Fintype.card_fin,hcard] at he
    by_cases hb : (alive s 5).card = 0
    · refine main (fun i => if i ∈ d.ok then 1 else 0)
        (fun _ => by split <;> norm_num) 1 (by norm_num) ?_ ?_
      · intro v hv
        obtain ⟨f,hh,_⟩ := hp v hv
        refine ⟨f,hh,?_⟩
        obtain ⟨_,_,_,_,ok,_⟩ := hs v hv
        simp [ok]
      · rw [ind,mul_one,div_one,price,if_neg (not_lt.mpr he), if_pos (by omega)]
        exact (pow_le_pow_left₀ (sum_nonneg (fun i _ => law.pos i)) law.safe _).trans
          (avoid_upper _ u hu')
    · have hpos := lt_of_lt_of_le zero_lt_one (ge q a)
      apply main (envelope s d a) (envelopeNN s d a) _ (pow_pos hpos _) hp
      refine le_trans ?_ (price_upper (q:=q) (u:=u) (h:=interiors s) (e:=ends s)
        (t:=a) (positive ⟨q,by omega⟩ ⟨6,by decide⟩) he (by omega))
      rw [show 32-2*interiors s-ends s = (alive s 5).card by omega]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (sum_nonneg (fun i _ => mul_nonneg (law.pos i)
        (envelopeNN s d a i))) (one_draw law a hq' hu hu' (by omega)) _
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    unfold perPattern
    positivity
end
end Alias29.Header.Price
