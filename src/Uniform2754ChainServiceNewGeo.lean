import Uniform2754ChainServiceNewJoint
import Uniform2754ChainServiceSaltMachineNewQuote

namespace Uniform2753.Service.Fee.Ordinary
open Alias29.SearchCost ShrincsGolfCandidate.Match Finset BigOperators
open ShrincsGolfCandidate.Match.Shp
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]

/-- Prefix-count argument from Alias29PortShape with a general label set. -/
lemma prefixBound (n s T : ℕ) (hs : s ≤ n + n) :
    pr (fun h : Tape n R => (disc same (left h) (right h) s).length < T) ≤
      pT R ((s + 1) / 2) (s / 2) T := by
  classical
  have hb : Bal (id : R → R) := fun r => by simp [filter_eq']
  set I : Finset (Fin n ⊕ Fin n) := ({i : Fin n | i.1 < (s + 1) / 2} : Finset _).map .inl
  set J : Finset (Fin n ⊕ Fin n) := ({i : Fin n | i.1 < s / 2} : Finset _).map .inr
  have cI : ∀ k ≤ n, #({i : Fin n | i.1 < k} : Finset _) = k := by
    intro k hk
    refine Eq.trans ?_ (card_range k)
    refine card_bij (fun i _ => i.1) (fun i hi => mem_range.2 (mem_filter.1 hi).2)
      (fun i _ j _ h => Fin.ext h) fun j hj => ⟨⟨j, (mem_range.1 hj).trans_le hk⟩, ?_, rfl⟩
    simpa using hj
  refine le_trans (pr_mono fun h hh => ?_) (pr_cntS_le id hb I J (by rw [disjoint_left]; simp [I, J])
    (by rw [card_map, cI _ (by omega)]) (by rw [card_map, cI _ (by omega)]))
  refine lt_of_le_of_lt (le_of_eq ?_) hh
  unfold left right row
  rw [disc_length _ _ _ _ _ hs, ← sum_product', sum_boole]
  simp only [Nat.cast_id, cntS]
  symm
  refine card_bij' (fun p hp => (Sum.inl ⟨p.1, ?_⟩, Sum.inr ⟨p.2, ?_⟩))
    (fun q _ => (q.1.elim (fun i => i.1) (fun i => i.1), q.2.elim (fun i => i.1) (fun i => i.1))) ?_ ?_ ?_ ?_
  · have := (mem_product.1 (mem_filter.1 hp).1).1; rw [mem_range] at this; omega
  · have := (mem_product.1 (mem_filter.1 hp).1).2; rw [mem_range] at this; omega
  · intro p hp
    simp only [mem_filter, mem_product, mem_range, same, decide_eq_true_eq] at hp
    have a1 : p.1 < n := by omega
    have a2 : p.2 < n := by omega
    simp only [a1, a2, dif_pos] at hp
    simp [I, J, hp.1.1, hp.1.2, hp.2]
  · rintro ⟨q1, q2⟩ hq
    simp only [I, J, mem_filter, mem_product, mem_map, mem_univ, true_and] at hq
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb', rfl⟩⟩, e⟩ := hq
    simp [same, ha, hb', a.2, b.2] at e ⊢
    exact e
  · intro p hp; rfl
  · rintro ⟨q1, q2⟩ hq
    simp only [I, J, mem_filter, mem_product, mem_map, mem_univ, true_and] at hq
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb', rfl⟩⟩, e⟩ := hq
    rfl

def ordinate (A : List ℕ) (i : ℕ) : ℝ := (A.getD i 0 : ℝ) / S

theorem discrete {C : ℕ} (z : ℝ) (A B : List ℕ) (T : ℕ)
    (inc : ∀ s < 2*C, cost z A B s ≤ cost z A B (s+1)) :
    (𝔼 h : Tape C R, cost z A B (reach h T)) ≤
      cost z A B 0 + ∑ s ∈ range (2*C),
        pT R ((s+1)/2) (s/2) T * (cost z A B (s+1) - cost z A B s) := by
  have size (h : Tape C R) : reach h T ≤ 2*C := by
    unfold reach tauH
    refine (card_filter_le _ _).trans ((card_range _).le.trans ?_)
    simp [left,right,two_mul]
  rw [expect_congr rfl fun h _ => abel (cost z A B) _ _ (size h),
    expect_add_distrib,Fintype.expect_const,expect_sum_comm]
  refine add_le_add_right (sum_le_sum fun s hs => ?_) _
  rw [← expect_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (inc s (mem_range.mp hs)))
  refine le_trans (b := pr (fun h : Tape C R => s < reach h T)) ?_ ?_
  · unfold pr
    exact le_of_eq (expect_congr rfl fun h _ => by by_cases e : s < reach h T <;> simp [e])
  exact (pr_mono fun h hh => ((lt_tauH _ _ _ _ _).mp hh).2).trans
    (prefixBound C s T (by rw [mem_range] at hs; omega))

theorem finalBill {za zn : ℕ} {J : Bill} {A B : List ℕ} (n : ℕ)
    (h : checkBill za zn J A B = true) {z : ℝ} (hz : 1 ≤ z)
    (ha : za ≤ z*S) (hn : z*S ≤ zn) (mA : Mon A) (mB : Mon B) :
    geo ((J.B : ℝ)/Tt) n
      (fun T => z^T * step z (J.b+1) J.C (ordinate A) (ordinate B) T) ≤
        (J.R:ℝ)/S := by
  let x : ℝ := (J.B:ℝ)/Tt
  let y := 1 - (1-x)*z
  let P := fun s : ℕ => sv (Fin (J.b+1)) y ((s+1)/2) (s/2)
  have g := J.good (Bool.and_eq_true_iff.mp h).1 hz ha hn rfl rfl
  have x0 : 0 ≤ x := by unfold x; positivity
  have anti : ∀ s t, s ≤ t → P t ≤ P s :=
    fun s t e => sv_anti g.y0.le g.y1 (by omega) (by omega)
  obtain ⟨⟨la,lb⟩,key⟩ := checkBill_ok h hz ha hn rfl rfl mA mB (P:=P)
    (le_of_eq (by simp [P,sv,cnt])) anti fun s hs =>
      sv_le g.y0.le g.y1 _ _ hs (r := ((J.b+1:ℕ):ℝ)) (by rw [Fintype.card_fin])
  have inc := cost_mono hz mA mB la lb
  refine (geo_tilt g.x1 hz rfl g.y0 n _ ?_).trans
    ((mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg x0 (zero_le_one.trans hz))
      g.y0.le)).trans key)
  · intro t
    exact expect_nonneg fun _ _ => by unfold G ordinate; have := zero_le_one.trans hz; positivity
  refine (geo_mono g.y0.le g.y1 n fun T _ =>
    discrete (R:=Fin (J.b+1)) z A B T inc).trans ?_
  rw [geo_lin _ _ _ _ _ fun s t => pT (Fin (J.b+1)) ((s+1)/2) (s/2) t]
  exact add_le_add_right (sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_right (geo_pT g.y1 _ _ _) (sub_nonneg.mpr (inc _ (mem_range.mp hs)))) _

#print axioms finalBill
end
end Uniform2753.Service.Fee.Ordinary
