import Alias29HeaderProduct
namespace Alias29.Header.Price
open Finset
noncomputable section
variable {q : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] (s : Stream q) (d : Draw Ω)
attribute [local irreducible] alive hit
set_option maxHeartbeats 800000

def aligned (s' : Stream q) (v : Fin q → Ω) : Prop :=
  s'.z = s.z ∧ alive s' 5 = alive s 5 ∧ witnessKeys s' = witnessKeys s ∧
  (∀ i, v i ∈ d.ok) ∧
  ∃ t : Tracks s', ∃ e : Emissions s',
    (∀ i j, j ≤ 10 → (t.p i j).val = d.visit (v i) j) ∧
    ∀ i j, j ≤ 16 → e.u i j = d.emit (v i) j

def specified (c : ℕ) := univ.filter fun x => d.visit x 4 = key s 4 c

theorem envelopeNN (t : ℕ) (i : Ω) : 0 ≤ envelope s d t i := by
  have hx := ge q t
  have h0 := le_trans zero_le_one hx
  unfold envelope
  split
  · refine add_nonneg (pow_nonneg h0 _) (sum_nonneg ?_)
    intro k _
    unfold correction ip fp
    split_ifs <;> apply add_nonneg <;>
      first | exact le_rfl | exact mul_nonneg (pow_nonneg h0 _) (sub_nonneg.mpr (one_le_pow₀ hx))
  · exact le_rfl

variable {s d}
theorem eq_site {s' : Stream q} (h : s'.z = s.z) (j : ℕ) : key s' j = key s j := by
  funext i; simp [key,h]

theorem eq_point {s' : Stream q} (h : s'.z = s.z) (ha : alive s' 5 = alive s 5) (n u : ℕ) :
    points s' n u = points s n u := by
  ext x; rw [points, points,mem_filter,mem_filter]; simp only [site,pool,h,ha]

theorem copy_fee {s' : Stream q} (v : Fin q → Ω)
    (hz : s'.z = s.z) (ha : alive s' 5 = alive s 5)
    (t : Tracks s') (e : Emissions s')
    (ht : ∀ i j, j ≤ 10 → (t.p i j).val = d.visit (v i) j)
    (he : ∀ i j, j ≤ 16 → e.u i j = d.emit (v i) j)
    (i : Fin q) (h : v i ∈ d.ok) (a : ℕ) :
    base q a ^ fullFee (weight q) t e i ≤ envelope s d a (v i) := by
  have hh (F : Finset ℕ) (j : ℕ) (hj : j ≤ 10) :
      i ∈ pay t j F ↔ v i ∈ atSet s d j F := by
    simp [pay,atSet,ht _ _ hj,eq_site hz]
  refine (fee_control t e i (ge q a)).trans_eq ?_
  rw [envelope,if_pos h]
  congr 1
  · congr 1
    unfold lateFee lateScore
    simp only [hh _ 10 (by decide)]
    have hc : keys10 s' = keys10 s := by simp [keys10,pool,ha]
    rw [hc]
    congr 1
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [he _ _ (by omega),eq_point hz ha]
  · apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    unfold correction I J
    have eq : pool s' k = pool s k := by simp [pool,ha]
    simp only [ha,eq,hh _ (5+k) (by omega)]

theorem pick {s' : Stream q} {v : Fin q → Ω} (hm : aligned s d s' v) (a : ℕ)
    (hq : 0 < q) (hq' : q ≤ 78)
    (hc : (alive s 5).card + 2*interiors s + ends s = 32) :
    ∃ f : (witnessKeys s) ↪ Fin q, (∀ c, v (f c) ∈ specified s d c.val) ∧
      base q a ^ target q (interiors s) (ends s) ≤ ∏ i ∈ univ \ used f, envelope s d a (v i) := by
  obtain ⟨hz,ha,hw,ok,t,e,ht,he⟩ := hm
  obtain ⟨f,hf,hk,_,h⟩ := free_threshold (dual ⟨q,by omega⟩) t e le_rfl hq
  have hs : ends s' = ends s := by rw [← ends_count,← ends_count s,hw]
  have hh : interiors s' = interiors s := by
    have u := active_count s'
    rw [hw,active_count,hs] at u
    omega
  rw [hw] at hf hk h
  let F : (witnessKeys s) ↪ Fin q :=
    ⟨fun x => f x.val, fun x y heq => Subtype.ext (hf x.property y.property heq)⟩
  refine ⟨F,?_,?_⟩
  · intro c
    simp only [specified,mem_filter,mem_univ,true_and]
    change d.visit (v (f c.val)) 4 = _
    rw [← ht _ _ (by decide),← hk _ c.property,eq_site hz]
  have hu : used F = (witnessKeys s).image f := by
    ext i
    simp [used,F];constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨x,y,z⟩
  rw [hu]
  rw [hs,hh,ha] at h
  have h0 : target q (interiors s) (ends s) ≤
      ∑ i ∈ univ \ (witnessKeys s).image f, fullFee (weight q) t e i := by
    dsimp only [target]
    rw [show 32-2*interiors s-ends s=(alive s 5).card by omega,
      scale, Nat.mul_comm (lateCap _ _), Nat.mul_assoc (ends s)]
    change weight q 0 * (alive s 5).card ≤
      (interiors s+ends s)*lateCap (weight q) (alive s 5).card + ends s*(2*weight q 6) +
        ∑ i ∈ univ \ (witnessKeys s).image f, fullFee (weight q) t e i at h
    omega
  refine (pow_le_pow_right₀ (ge q a) h0).trans ?_
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => pow_nonneg (zero_le_one.trans (ge q a)) _) (fun i _ => copy_fee v hz ha t e ht he i (ok i) a)

end
end Alias29.Header.Price

-- Paired timing sample of twenty modules.
