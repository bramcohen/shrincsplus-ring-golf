import Alias29HeaderWeights
import Alias29Geometry
import Mathlib.Data.Fintype.Card
namespace Alias29.Header
open Finset Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 500000

variable {q : ℕ} {s : Stream q}
structure Tracks (s : Stream q) where
  p : Fin q → ℕ → Fin 2049
  d : Fin q → ℕ → Bool
  follow : ∀ i j, p i (j+1) =
      ⟨(2*(p i j).val+(d i j).toNat)%2049, Nat.mod_lt _ (by decide)⟩
  cover : ∀ j, ∀ x ∈ s.V j, ∃ i, (p i j).val = x

variable (t : Tracks s)
def hit (j : ℕ) := (univ : Finset (Fin q)).filter fun i =>
  (t.p i j).val ∈ (range (2^j+1)).image (key s j)

theorem hit_iff (j : ℕ) (i : Fin q) :
    i ∈ hit t j ↔ ∃ c ≤ 2^j, key s j c = (t.p i j).val := by
  simp [hit]

theorem relative {i : Fin q} {j c : ℕ} (e : key s j c = (t.p i j).val) :
    same (1024+c) (orient false s.z (t.p i j).val j) := by
  rw [← e]
  unfold same orient key Short2755.Primary.RootGame.Alias29.Geometry.size
  simp only [Bool.false_eq_true, if_false, Int.natCast_emod, Int.natCast_add,
    Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat]
  omega

theorem hitReach {i : Fin q} {j c n : ℕ} (e : key s j c = (t.p i j).val) :
    reaches (1024+(c:ℤ)) n (orient false s.z (t.p i (j+n)).val (j+n)) := by
  obtain ⟨v,hv,lv,ev⟩ := orientReach false s.z j (tapeReach (t.p i) (t.d i) (t.follow i) j n)
  refine ⟨v,hv,lv,?_⟩
  have he := relative t e
  unfold same at *
  rw [Int.add_emod, Int.mul_emod, he, ← Int.mul_emod, ← Int.add_emod]
  exact ev

theorem exclusive {i : Fin q} {j k : ℕ} (hj : i ∈ hit t j) (hk : i ∈ hit t k)
    (hlt : j < k) (hm : k ≤ 9) : False := by
  obtain ⟨c,hc,e⟩ := (hit_iff t _ _).mp hj
  obtain ⟨b,hb,f⟩ := (hit_iff t _ _).mp hk
  obtain ⟨n,rfl⟩ : ∃ n, k = j+(n+1) := ⟨k-j-1,by omega⟩
  have he := hitReach t (n:=n+1) e
  refine wholeUnique (j:=j) he (by omega) ?_ hm ⟨b,by omega,?_,relative t f⟩
  · unfold Short2755.Primary.RootGame.Alias29.Geometry.size; exact_mod_cast hc
  · unfold Short2755.Primary.RootGame.Alias29.Geometry.size; exact_mod_cast hb

theorem pack (a n : ℕ) (h : a+n ≤ 10) :
    (∑ j ∈ range n, (hit t (a+j)).card) ≤ q := by
  have dis : (range n : Set ℕ).PairwiseDisjoint (fun j => hit t (a+j)) := by
    intro i hi j hj hne
    simp only [mem_coe,mem_range] at hi hj
    apply disjoint_left.mpr
    intro l h1 h2
    rcases lt_or_gt_of_ne hne with hij|hij
    · exact exclusive t h1 h2 (by omega) (by omega)
    · exact exclusive t h2 h1 (by omega) (by omega)
  rw [← card_biUnion dis]
  exact le_trans (card_le_univ _) (Fintype.card_fin _).le

theorem bound_lost (t : Tracks s) (j : ℕ) (hj : j ≤ 10) :
    (lost s j).card ≤ 2*(hit t j).card := by
  have h (y : ℕ) (hy : y ∈ lost s j) :
      (y+1)/2 ≤ 2^j ∧ ∃ i ∈ hit t j, (t.p i j).val = key s j ((y+1)/2) := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    have h0 := children_mem.mp a
    have h1 := size s h0
    have h2 : cut s j y := by
      by_contra m
      exact b ((step s).mpr ⟨h0,m⟩)
    unfold cut at h2
    rw [if_pos (by omega)] at h2
    obtain ⟨i,hi⟩ := t.cover _ _ h2
    exact ⟨by omega,i,(hit_iff t _ _).mpr ⟨_,by omega,hi.symm⟩,hi⟩
  let D := (hit t j).image (fun i => (t.p i j).val)
  refine le_trans (b := (range 2 ×ˢ D).card) ?_ ?_
  · apply card_le_card_of_injOn (fun y => (y%2,key s j ((y+1)/2)))
    · intro y hy
      obtain ⟨_,i,hi,e⟩ := h y hy
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt y (by decide)),mem_image.mpr ⟨i,hi,e⟩⟩
    · intro x hx y hy e
      have hx' := (h _ hx).1
      have hy' := (h _ hy).1
      have m := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      simp only [Prod.mk.injEq,key] at e
      omega
  · rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ card_image_le

theorem late_bound (s : Stream q) {j : ℕ} (h : 11 ≤ j) :
    (lost s j).card ≤ 2^(j-10)*q := by
  have sub : alive s (j-10) ⊆ range (2^(j-10)) :=
    fun _ hy => mem_range.mpr (size s hy)
  have ht := late s (j-10) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at ht
  have h1 := card_le_card sub
  rw [card_range] at h1
  exact ht.trans (Nat.mul_le_mul_right q h1)
end Alias29.Header

-- rss41003
