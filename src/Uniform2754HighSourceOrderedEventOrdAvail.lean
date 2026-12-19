import Uniform2754HighSourceOrderedEventOrdGeom
/-!
Availability lemma (amine, after Dan's note).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names (`av*`).

A *run* is a pair of antipodal intervals `avIvl x l` and `avIvl (sh x) l` of `l` consecutive sites each, so it pins `2 l` sites.
Since `x` and `sh x` share the kid `2 x`, the kids of a run form ONE interval of `2 l + 1` sites (`avRun_kids`, `card_avRun_kids`).
`avail_card`: if the slice `T` lies in `U` together with `R` runs of half-lengths `l 0, ..., l (R-1)` and `roots` has at most one
site, then `card (kids (T ∪ roots)) ≤ L + R + 2 * card U + 2` with `L = ∑ r < R, 2 * l r` the number of pinned sites.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- `l` consecutive sites starting at `x`. -/
def avIvl (x : Site) (l : ℕ) : Finset Site :=
  (Finset.range l).image fun i => (⟨(x.val + i) % 2049, Nat.mod_lt _ (by norm_num)⟩ : Site)

theorem mem_avIvl {x : Site} {l : ℕ} {c : Site} :
    c ∈ avIvl x l ↔ ∃ i, i < l ∧ c.val = (x.val + i) % 2049 := by
  unfold avIvl
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, Fin.ext h.symm⟩

theorem card_avIvl_le (x : Site) (l : ℕ) : (avIvl x l).card ≤ l :=
  Finset.card_image_le.trans (Finset.card_range l).le

theorem av_kids_mono {A B : Finset Site} (h : A ⊆ B) : kids A ⊆ kids B := by
  intro c hc
  obtain ⟨x, hx, b, rfl⟩ := (mem_kids _ _).1 hc
  exact (mem_kids _ _).2 ⟨x, h hx, b, rfl⟩

theorem av_kids_union (A B : Finset Site) : kids (A ∪ B) = kids A ∪ kids B := by
  ext c
  simp only [mem_kids, Finset.mem_union]
  constructor
  · rintro ⟨x, hx | hx, b, h⟩
    · exact Or.inl ⟨x, hx, b, h⟩
    · exact Or.inr ⟨x, hx, b, h⟩
  · rintro (⟨x, hx, b, h⟩ | ⟨x, hx, b, h⟩)
    · exact ⟨x, Or.inl hx, b, h⟩
    · exact ⟨x, Or.inr hx, b, h⟩

theorem av_kids_biUnion {ι : Type} (s : Finset ι) (f : ι → Finset Site) :
    kids (s.biUnion f) ⊆ s.biUnion (fun r => kids (f r)) := by
  intro c hc
  obtain ⟨x, hx, b, rfl⟩ := (mem_kids _ _).1 hc
  obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.1 hx
  exact Finset.mem_biUnion.2 ⟨r, hr, (mem_kids _ _).2 ⟨x, hxr, b, rfl⟩⟩

theorem av_card_kids_le (Y : Finset Site) : (kids Y).card ≤ 2 * Y.card := by
  have h1 : (Y ×ˢ (Finset.univ : Finset Bool)).card = Y.card * 2 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have h2 : (kids Y).card ≤ (Y ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
  omega

/-- The kids of a run (two antipodal intervals of `l` sites) form one interval of `2 l + 1` sites. -/
theorem avRun_kids (x : Site) (l : ℕ) :
    kids (avIvl x l ∪ avIvl (sh x) l) ⊆ avIvl ⟨(2 * x.val + 2048) % 2049, Nat.mod_lt _ (by norm_num)⟩ (2 * l + 1) := by
  intro c hc
  obtain ⟨y, hy, b, rfl⟩ := (mem_kids _ _).1 hc
  have hb : b.toNat ≤ 1 := Bool.toNat_le b
  rcases Finset.mem_union.1 hy with h | h
  · obtain ⟨i, hi, hyv⟩ := mem_avIvl.1 h
    refine mem_avIvl.2 ⟨2 * i + b.toNat + 1, by omega, ?_⟩
    show (2 * y.val + b.toNat) % 2049 = ((2 * x.val + 2048) % 2049 + (2 * i + b.toNat + 1)) % 2049
    omega
  · obtain ⟨i, hi, hyv⟩ := mem_avIvl.1 h
    refine mem_avIvl.2 ⟨2 * i + b.toNat, by omega, ?_⟩
    have hs : (sh x).val = (x.val + 1024) % 2049 := rfl
    show (2 * y.val + b.toNat) % 2049 = ((2 * x.val + 2048) % 2049 + (2 * i + b.toNat)) % 2049
    omega

theorem card_avRun_kids (x : Site) (l : ℕ) :
    (kids (avIvl x l ∪ avIvl (sh x) l)).card ≤ 2 * l + 1 :=
  (Finset.card_le_card (avRun_kids x l)).trans (card_avIvl_le _ _)

/-- Availability: a slice made of `R` runs (half-lengths `l r`) and a set `U` of unpaired sites, with at most one root,
has at most `L + R + 2 U + 2` kids, where `L = ∑ r < R, 2 * l r` is the number of pinned sites. -/
theorem avail_card (R : ℕ) (x : ℕ → Site) (l : ℕ → ℕ) (U roots T : Finset Site)
    (hroots : roots.card ≤ 1)
    (hT : T ⊆ U ∪ (Finset.range R).biUnion (fun r => avIvl (x r) (l r) ∪ avIvl (sh (x r)) (l r))) :
    (kids (T ∪ roots)).card ≤ (∑ r ∈ Finset.range R, 2 * l r) + R + 2 * U.card + 2 := by
  have h1 : kids (T ∪ roots) ⊆
      (kids U ∪ (Finset.range R).biUnion (fun r => kids (avIvl (x r) (l r) ∪ avIvl (sh (x r)) (l r)))) ∪
        kids roots := by
    rw [av_kids_union]
    refine Finset.union_subset_union ?_ (Finset.Subset.refl _)
    refine (av_kids_mono hT).trans ?_
    rw [av_kids_union]
    exact Finset.union_subset_union (Finset.Subset.refl _) (av_kids_biUnion _ _)
  have h2 := (Finset.card_le_card h1).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hA := av_card_kids_le U
  have hC : (kids roots).card ≤ 2 := (av_card_kids_le roots).trans (by omega)
  have hB : ((Finset.range R).biUnion
      (fun r => kids (avIvl (x r) (l r) ∪ avIvl (sh (x r)) (l r)))).card ≤
        ∑ r ∈ Finset.range R, (2 * l r + 1) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => card_avRun_kids (x r) (l r))
  have hsum : ∑ r ∈ Finset.range R, (2 * l r + 1) = (∑ r ∈ Finset.range R, 2 * l r) + R := by
    rw [Finset.sum_add_distrib]
    simp
  omega

end

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
