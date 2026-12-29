import Uniform2752InteriorFoldSieve
import Alias29ContactsFrontier

/-!
# First Lemma 1: cells that must be covered

First Lemma 1 (`docs/reduction/Uniform2754WorkerThreeEarlyFirst.md`, *Cells that must be covered*),
inequality (1), at one date, in any frame `f` whose site is `Joined` with height `46 − t` at date `t`
and not visited (the hypotheses of `FrameOf.frontier`; `firstCone` supplies them at the first
sibling, with `t = i + 1`).

Let `G` be a set of depth-nine cells (coordinates in `[0, 512)`) and `X` those blocked by markers
of ages below nine.  `resid h G` is the set of residues `(2^h x + t) mod 2049`, `x ∈ G`, `t < 2^h`,
so `M_h(G) = |resid h G|`.

* `desc_frame`: the `h`-step descendants of a site at coordinate `z` include one at each
  coordinate `2^h z + t`, `0 ≤ t < 2^h`.
* `cells_bound`: `M_h(G) + q ≤ K (t+9+h) + q 2^h + 2^h |X|` when the known sites at `t+9+h` number
  at most `K (t+9+h)`, that is `M_h(G) ≤ C_h + 2^h |X|` with `C_h = K + q (2^h − 1)` at this date.
  The open cells of `G` are `Joined` at `t + 9` (`frontier`); their images are bounded by
  `cone_known`, and the cells of `X` add at most `2^h` residues each.
* `resid_two`: for `h = 2` there is no overlap (`4 · 512 = 2048 < 2049`), so `M_2(G) = 4 |G|`, and
  `cells_two`: `4 |G| + q ≤ K + 4 q + 4 |X|`, the simpler bound `|X| ≥ R − ⌊C_2(q)/4⌋`.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The residue of a site's coordinate at depth `i` in a frame. -/
def coord (f : FrameOf) (i : ℕ) (y : Site) : ℤ :=
  (Geometry.orient f.reverse f.site.val y.val i) % 2049

theorem coord_of {f : FrameOf} {i : ℕ} {y : Site} {z : ℤ} (h : f.atSite i y z) :
    coord f i y = z % 2049 := h

theorem at_congr' {f : FrameOf} {i : ℕ} {y : Site} {a b : ℤ} (h : f.atSite i y a)
    (e : a = b) : f.atSite i y b := e ▸ h

/-- Descendants reach every coordinate below. -/
theorem desc_frame (f : FrameOf) : ∀ (h i : ℕ) (y : Site) (z : ℤ), f.atSite i y z →
    ∀ t : ℤ, 0 ≤ t → t < 2^h → ∃ w ∈ desc h y, f.atSite (i+h) w (2^h * z + t)
  | 0, i, y, z, hy, t, t0, t1 => by
    have : t = 0 := by norm_num at t1; omega
    subst this
    exact ⟨y, by simp [desc], at_congr' hy (by ring)⟩
  | h+1, i, y, z, hy, t, t0, t1 => by
    have P : (0:ℤ) < 2^h := by positivity
    rw [pow_succ] at t1
    let cb : Bool := decide ((2:ℤ)^h ≤ t)
    have cv : ((cb.toNat : ℕ) : ℤ) * 2^h ≤ t ∧ t - (cb.toNat : ℤ) * 2^h < 2^h := by
      by_cases e : (2:ℤ)^h ≤ t
      · have hc : cb = true := decide_eq_true e
        rw [hc]; simp only [Bool.toNat_true, Nat.cast_one, one_mul]; exact ⟨e, by linarith⟩
      · have hc : cb = false := decide_eq_false e
        rw [hc]; simp only [Bool.toNat_false, Nat.cast_zero, zero_mul, sub_zero]
        exact ⟨t0, not_le.mp e⟩
    have s := f.stepSite hy cb
    obtain ⟨w, hw, hat⟩ := desc_frame f h (i+1) _ _ s (t - (cb.toNat : ℤ) * 2^h) (by linarith)
      cv.2
    refine ⟨w, ?_, ?_⟩
    · show w ∈ desc h (step y false) ∪ desc h (step y true)
      cases hb : f.turnBit cb
      · rw [hb] at hw; exact mem_union_left _ hw
      · rw [hb] at hw; exact mem_union_right _ hw
    · rw [show i + (h+1) = i + 1 + h by ring]
      refine at_congr' hat ?_
      rw [pow_succ]; ring

/-- The residues `(2^h x + t) mod 2049`. -/
def resid (h : ℕ) (G : Finset ℤ) : Finset ℤ :=
  (G ×ˢ range (2^h)).image fun q => (2^h * q.1 + (q.2 : ℤ)) % 2049

theorem card_resid_le (h : ℕ) (G : Finset ℤ) : (resid h G).card ≤ G.card * 2^h := by
  unfold resid
  refine card_image_le.trans ?_
  rw [card_product, card_range]

theorem resid_union (h : ℕ) (A B : Finset ℤ) : resid h (A ∪ B) ⊆ resid h A ∪ resid h B := by
  intro r hr
  obtain ⟨⟨x, t⟩, hq, rfl⟩ := mem_image.mp hr
  obtain ⟨hx, ht⟩ := mem_product.mp hq
  rcases mem_union.mp hx with a | b
  · exact mem_union_left _ (mem_image.mpr ⟨(x, t), mem_product.mpr ⟨a, ht⟩, rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨(x, t), mem_product.mpr ⟨b, ht⟩, rfl⟩)

variable {H : Type} [Fintype H]

/-- **First Lemma 1 (1)** at one date: `M_h(G) ≤ C_h + 2^h |X|`. -/
theorem cells_bound (f : FrameOf) (p : Tapes H) (t : ℕ) (hj : Joined p (46 - t) t f.site)
    (hv : ¬ Visited p t f.site) (h : ℕ) (th : t + 9 + h ≤ 46) (G : Finset ℤ)
    (G0 : ∀ z ∈ G, 0 ≤ z ∧ z < 512) (K : ℕ → ℕ)
    (hK : (Wave.known p (t+9+h)).card ≤ K (t+9+h)) :
    (resid h G).card + Fintype.card H ≤
      K (t+9+h) + Fintype.card H * 2^h + 2^h * (G.filter fun z => f.blocked p t 9 z).card := by
  obtain ⟨X, hX⟩ : ∃ X : Finset ℤ, X = G.filter fun z => f.blocked p t 9 z := ⟨_, rfl⟩
  obtain ⟨Go, hGo⟩ : ∃ Go : Finset ℤ, Go = G.filter fun z => ¬ f.blocked p t 9 z := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨O, hOdef⟩ : ∃ O : Finset Site, O = univ.filter fun y =>
      Joined p (46 - (t+9)) (t+9) y ∧ ∃ z ∈ Go, f.atSite 9 y z := ⟨_, rfl⟩
  have hO : ∀ y ∈ O, Joined p (46 - (t+9)) (t+9) y := fun y hy => by
    rw [hOdef] at hy; exact (mem_filter.mp hy).2.1
  have cone := cone_known p O (t+9) h (by omega) hO K hK
  -- open cells give residues of the cone
  have sub : resid h Go ⊆ (O.biUnion (desc h)).image (coord f (9+h)) := by
    intro r hr
    obtain ⟨⟨z, s⟩, hq, hzr⟩ := mem_image.mp hr
    obtain ⟨hz, hs⟩ := mem_product.mp hq
    have hz' : z ∈ G ∧ ¬ f.blocked p t 9 z := by rw [hGo] at hz; exact mem_filter.mp hz
    have b := G0 z hz'.1
    have fr := FrameOf.frontier f p t hj hv 9 (by omega) z b.1
      (lt_of_lt_of_eq b.2 (by norm_num [Geometry.size]))
    obtain ⟨y, hy, jy, -⟩ := fr.resolve_left hz'.2
    have yO : y ∈ O := by
      rw [hOdef]
      refine mem_filter.mpr ⟨mem_univ _, ?_, z, hz, hy⟩
      rwa [show 46 - (t+9) = 46 - t - 9 by omega]
    have s1 : (s : ℤ) < 2^h := by exact_mod_cast mem_range.mp hs
    obtain ⟨w, hw, hat⟩ := desc_frame f h 9 y z hy s (by positivity) s1
    refine mem_image.mpr ⟨w, mem_biUnion.mpr ⟨y, yO, hw⟩, ?_⟩
    rw [coord_of hat, ← hzr]
  have c1 : (resid h Go).card ≤ (O.biUnion (desc h)).card :=
    (card_le_card sub).trans card_image_le
  have split : G = Go ∪ X := by
    ext z
    rw [hGo, hX, mem_union, mem_filter, mem_filter]
    constructor
    · intro hz; by_cases b : f.blocked p t 9 z
      · exact Or.inr ⟨hz, b⟩
      · exact Or.inl ⟨hz, b⟩
    · rintro (⟨hz, -⟩ | ⟨hz, -⟩) <;> exact hz
  have c2 : (resid h G).card ≤ (resid h Go).card + (resid h X).card := by
    rw [split]
    exact (card_le_card (resid_union h Go X)).trans (card_union_le _ _)
  have c3 := card_resid_le h X
  have : X.card * 2^h = 2^h * X.card := Nat.mul_comm _ _
  omega

/-- For `h = 2` the residues do not overlap. -/
theorem resid_two (G : Finset ℤ) (G0 : ∀ z ∈ G, 0 ≤ z ∧ z < 512) : (resid 2 G).card = 4 * G.card := by
  unfold resid
  rw [card_image_of_injOn, card_product, card_range]
  · ring
  intro a ha b hb e
  obtain ⟨ha1, ha2⟩ := mem_product.mp ha
  obtain ⟨hb1, hb2⟩ := mem_product.mp hb
  have A := G0 _ ha1
  have B := G0 _ hb1
  have sa : a.2 < 4 := by simpa using ha2
  have sb : b.2 < 4 := by simpa using hb2
  simp only at e
  have ea : (2^2 * a.1 + (a.2 : ℤ)) % 2049 = 2^2 * a.1 + a.2 := Int.emod_eq_of_lt (by omega) (by omega)
  have eb : (2^2 * b.1 + (b.2 : ℤ)) % 2049 = 2^2 * b.1 + b.2 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [ea, eb] at e
  have : a.1 = b.1 ∧ a.2 = b.2 := by omega
  exact Prod.ext this.1 this.2

/-- The simpler bound at `h = 2`: `|X| ≥ R − ⌊C₂(q)/4⌋`. -/
theorem cells_two (f : FrameOf) (p : Tapes H) (t : ℕ) (hj : Joined p (46 - t) t f.site)
    (hv : ¬ Visited p t f.site) (th : t + 11 ≤ 46) (G : Finset ℤ)
    (G0 : ∀ z ∈ G, 0 ≤ z ∧ z < 512) (K : ℕ → ℕ) (hK : (Wave.known p (t+9+2)).card ≤ K (t+9+2)) :
    4 * G.card + Fintype.card H ≤
      K (t+9+2) + 4 * Fintype.card H + 4 * (G.filter fun z => f.blocked p t 9 z).card := by
  have c := cells_bound f p t hj hv 2 (by omega) G G0 K hK
  rw [resid_two G G0] at c
  norm_num at c
  linarith

#print axioms desc_frame
#print axioms cells_bound
#print axioms resid_two
#print axioms cells_two
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
