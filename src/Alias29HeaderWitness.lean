import Alias29HeaderCombined
namespace Alias29.Header
open Finset
variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive hit

theorem no_fee (w : ℕ → ℕ) (t : Tracks s) (i : Fin q)
    (hi : i ∈ hit t 4) (n : ℕ) (hn : n < 5) : fee w t n i = 0 := by
  have hn' : i ∉ hit t (5+n) := fun h => exclusive t hi h (by omega) (by omega)
  have h1 : i ∉ pay t (5+n) (inside (pool s n)) := fun h =>
    hn' (included t (fun _ m => mem_union.mpr (.inl (mem_inter.mp m).1)) h)
  have h2 : i ∉ pay t (5+n) (fringe (pool s n)) := by
    intro m
    apply hn'
    refine included t ?_ m
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_union.mpr (.inl (run_mem.mp h).1)
    · exact mem_union.mpr (.inr (mem_sdiff.mp h).1)
  simp [fee,h1,h2]

def witnessKeys (s : Stream q) := (range 17).filter (fun x => key s 4 x ∈ s.V 4)

theorem active_count (s : Stream q) :
    (witnessKeys s).card = interiors s + ends s := by
  have h (L : Finset ℕ) : L.card = ∑ _i ∈ L, (1:ℕ) := by simp
  rw [witnessKeys,h,sum_filter,sum_range_succ (n:=16),sum_range_succ' (n:=15)]
  unfold interiors ends hot
  omega

theorem ends_count (s : Stream q) :
    (∑ c ∈ witnessKeys s, if c = 0 ∨ c = 16 then 1 else 0) = ends s := by
  rw [witnessKeys,sum_filter,sum_range_succ (n:=16),sum_range_succ' (n:=15)]
  have hp : (∑ i ∈ range 15, if key s 4 (i+1) ∈ s.V 4 then
      (if i+1 = 0 ∨ i+1 = 16 then 1 else 0) else 0) = (0 : ℕ) := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [if_neg (show ¬(i+1 = 0 ∨ i+1 = 16) by omega)]
    simp
  rw [hp]
  simp [ends,hot]

theorem choose_witness (t : Tracks s) (hq : 0 < q) :
    ∃ f : ℕ → Fin q, Set.InjOn f (witnessKeys s) ∧
      ∀ c ∈ witnessKeys s, key s 4 c = (t.p (f c) 4).val := by
  have h (c : ℕ) : ∃ i : Fin q, c ∈ witnessKeys s → key s 4 c = (t.p i 4).val := by
    by_cases hc : c ∈ witnessKeys s
    · obtain ⟨i,he⟩ := t.cover _ _ (mem_filter.mp hc).2
      exact ⟨i,fun _ => he.symm⟩
    · exact ⟨⟨0,hq⟩,fun m => (hc m).elim⟩
  let f c := Classical.choose (h c)
  have e : ∀ c ∈ witnessKeys s, key s 4 c = (t.p (f c) 4).val :=
    fun c hc => Classical.choose_spec (h c) hc
  refine ⟨f,?_,e⟩
  intro i hi j hj he
  have a := mem_range.mp (mem_filter.mp hi).1
  have b := mem_range.mp (mem_filter.mp hj).1
  have m := e i hi
  rw [he,← e j hj] at m
  unfold key at m
  omega

def allFee (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s) (i : Fin q) :=
  (∑ n ∈ range 5, fee w t n i) + lateFee w t e i

theorem witness_bound (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s)
    {c : ℕ} {i : Fin q} (hc : c ∈ witnessKeys s) (he : key s 4 c = (t.p i 4).val) :
    allFee w t e i ≤ lateCap w (alive s 5).card + (if c = 0 ∨ c = 16 then 1 else 0)*(2*w 6) := by
  have h := mem_range.mp (mem_filter.mp hc).1
  have h4 := (hit_iff t 4 i).mpr ⟨c,by omega,he⟩
  rw [allFee, sum_eq_zero (fun n hn => no_fee w t i h4 n (mem_range.mp hn)),zero_add]
  refine (late_bound_one w t e i).trans ?_
  by_cases hh : c = 0 ∨ c = 16
  · rw [if_pos hh]
    split <;> omega
  · have hn : i ∉ pay t 10 (keys10 s) := fun h =>
      exclude10 t (by omega) (by omega) he (included t (n:=5) Subset.rfl h)
    rw [if_neg hh,if_neg hn]
    omega

theorem threshold {m : ℕ} (d : Dual m) (t : Tracks s) (e : Emissions s)
    (hq : q ≤ m) (hp : 0 < q) :
    ∃ f : ℕ → Fin q, Set.InjOn f (witnessKeys s) ∧
      (∀ c ∈ witnessKeys s, key s 4 c = (t.p (f c) 4).val) ∧
      (univ \ (witnessKeys s).image f).card = q - (interiors s + ends s) ∧
      d.w 0*(alive s 5).card ≤
        (interiors s + ends s)*lateCap d.w (alive s 5).card + ends s*(2*d.w 6) +
        shared d.w s + ∑ i ∈ univ \ (witnessKeys s).image f, allFee d.w t e i := by
  obtain ⟨f,hf,hk⟩ := choose_witness t hp
  refine ⟨f,hf,hk,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_image_of_injOn hf,active_count,
        card_univ,Fintype.card_fin]
  have h := sum_le_sum (s:=witnessKeys s) (fun c hc => witness_bound d.w t e hc (hk c hc))
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_mul,ends_count,active_count] at h
  have g := sum_sdiff (f:=allFee d.w t e) (subset_univ ((witnessKeys s).image f))
  rw [sum_image hf] at g
  have u : d.w 0*(alive s 5).card ≤ shared d.w s + ∑ i, allFee d.w t e i :=
    combined d t e hq
  omega
end Alias29.Header
