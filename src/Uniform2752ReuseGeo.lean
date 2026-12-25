import Uniform2752ReuseStopped

/-! 2,752 reuse draft: Uniform2754ChainServiceNewGeo `prefixBound` and `discrete`. No 2,753 numeral.
`discrete` is stated for an arbitrary nondecreasing `c : ℕ → ℝ` (original: `cost z A B`, from
Alias29.SearchCost, not on main). `finalBill` is NOT ported (needs NewJoint, NewQuote: `Bill`, `checkBill`,
`geo`, `Tt`). -/

namespace Uniform2752.Reuse.Ordinary
open ShrincsGolfCandidate.Match Finset BigOperators
open ShrincsGolfCandidate.Match.Shp
open scoped Classical
set_option autoImplicit false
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

theorem discrete {C : ℕ} (c : ℕ → ℝ) (T : ℕ)
    (inc : ∀ s < 2*C, c s ≤ c (s+1)) :
    (𝔼 h : Tape C R, c (reach h T)) ≤
      c 0 + ∑ s ∈ range (2*C),
        pT R ((s+1)/2) (s/2) T * (c (s+1) - c s) := by
  have size (h : Tape C R) : reach h T ≤ 2*C := by
    unfold reach tauH
    refine (card_filter_le _ _).trans ((card_range _).le.trans ?_)
    simp [left,right,two_mul]
  rw [expect_congr rfl fun h _ => abel c _ _ (size h),
    expect_add_distrib,Fintype.expect_const,expect_sum_comm]
  refine add_le_add_right (sum_le_sum fun s hs => ?_) _
  rw [← expect_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (inc s (mem_range.mp hs)))
  refine le_trans (b := pr (fun h : Tape C R => s < reach h T)) ?_ ?_
  · unfold pr
    exact le_of_eq (expect_congr rfl fun h _ => by by_cases e : s < reach h T <;> simp [e])
  exact (pr_mono fun h hh => ((lt_tauH _ _ _ _ _).mp hh).2).trans
    (prefixBound C s T (by rw [mem_range] at hs; omega))

#print axioms prefixBound
#print axioms discrete
end
end Uniform2752.Reuse.Ordinary
