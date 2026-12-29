import Alias29ContactsRepair
import Alias29WaveDemand

/-!
# First-marker sieve: the cone bound, the ordered small sites, the falling product

Interior §3, *First witnesses and the date limits* (`docs/reduction/Uniform2754WorkerThreeInterior.md`)
and First Lemma 1 (`docs/reduction/Uniform2754WorkerThreeEarlyFirst.md`, *Cells that must be
covered*), for InteriorFold plan §3, *First-marker sieve*.

* `desc h y`: the sites `h` steps below `y` (`card_desc`: at most `2^h`).
* `desc_cover`: if `y` is `Joined` with height `n + h` at `t`, every `h`-step descendant is
  `Joined` with height `n` at `t + h`, or lies `h − 1 − i` steps below a site `Sent` at date
  `t + i` for some `i < h`.  This counts the single opposite turn per helper.
* `cone_card`: so the `h`-step image of a set of such sites has at most
  `|Joined n (t+h)| + q (2^h − 1)` sites, `q = |H|`.  `cone_known`: with `n = 46 − (t+h)` the
  first term is `known p (t+h)`, so with known-site caps `K` it is at most `K (t+h) + q (2^h − 1)`,
  the bound `C_h(q)` of First Lemma 1 at one date (the largest date `27 + 10 + 6 = 43`).
* `ordSum`: the positive polynomial on ordered distinct small sites.  `ordSum_ge`: if the occupied
  weight is at least `λ`, each weight is in `[0, W]` and `k = 0` or `W (k − 1) ≤ λ`, it is at
  least `∏_{d<k} (λ − W d)`, since after `d` choices the occupied weight is still at least
  `λ − W d`.  With `W = 8` this is the sieve's legality of `k′`.
* `fall r n = ∏_{l<n} (r − l)₊`, and `fall_mono`: its value at the band's upper endpoint
  dominates its value at every rate in the band (InteriorFrozen, *Selected schedule*).
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The sites `h` steps below `y`. -/
def desc : ℕ → Site → Finset Site
  | 0, y => {y}
  | h+1, y => desc h (step y false) ∪ desc h (step y true)

theorem card_desc : ∀ (h : ℕ) (y : Site), (desc h y).card ≤ 2^h
  | 0, y => by simp [desc]
  | h+1, y => by
    rw [desc, pow_succ]
    refine (card_union_le _ _).trans ?_
    have a := card_desc h (step y false)
    have b := card_desc h (step y true)
    omega

variable {H : Type} [Fintype H] (p : Tapes H)

/-- Every descendant of a `Joined` site is `Joined` at the end or below a sent site. -/
theorem desc_cover : ∀ (h t n : ℕ) (y : Site), Joined p (n+h) t y → ∀ z ∈ desc h y,
    Joined p n (t+h) z ∨ ∃ i < h, ∃ x, Sent p (t+i) x ∧ z ∈ desc (h-1-i) x
  | 0, t, n, y, hy, z, hz => by
    left
    have : z = y := by simpa [desc] using hz
    subst this
    simpa using hy
  | h+1, t, n, y, hy, z, hz => by
    have hy' : ∀ b, Joined p (n+h) (t+1) (step y b) ∨ Sent p t (step y b) := hy
    have hz' : ∃ b, z ∈ desc h (step y b) := by
      rcases mem_union.mp hz with e | e
      · exact ⟨false, e⟩
      · exact ⟨true, e⟩
    obtain ⟨b, hb⟩ := hz'
    rcases hy' b with j | s
    · rcases desc_cover h (t+1) n (step y b) j z hb with k | ⟨i, hi, x, sx, hx⟩
      · left
        rwa [show t + (h+1) = t + 1 + h by ring]
      · right
        refine ⟨i+1, by omega, x, by rwa [show t + (i+1) = t + 1 + i by ring], ?_⟩
        rwa [show h + 1 - 1 - (i+1) = h - 1 - i by omega]
    · right
      refine ⟨0, by omega, step y b, by simpa using s, ?_⟩
      rwa [show h + 1 - 1 - 0 = h by omega]

/-- The sent sites at a date. -/
def sentAt (t : ℕ) : Finset Site := univ.image fun j : H => step (p.pos j t) (!(p.dir j t))

theorem mem_sentAt {t : ℕ} {x : Site} (s : Sent p t x) : x ∈ sentAt p t := by
  obtain ⟨j, e⟩ := s
  exact mem_image.mpr ⟨j, mem_univ _, e⟩

theorem card_sentAt (t : ℕ) : (sentAt p t).card ≤ Fintype.card H := card_image_le

theorem geom (h : ℕ) : ∑ i ∈ range h, 2^(h-1-i) + 1 = 2^h := by
  rw [sum_range_reflect (fun i => 2^i) h]
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ, pow_succ]; omega

/-- **The cone bound** (First Lemma 1, at one date). -/
theorem cone_card (O : Finset Site) (t n h : ℕ) (hO : ∀ y ∈ O, Joined p (n+h) t y) :
    (O.biUnion (desc h)).card + Fintype.card H ≤
      (univ.filter fun z => Joined p n (t+h) z).card + Fintype.card H * 2^h := by
  have sub : O.biUnion (desc h) ⊆ (univ.filter fun z => Joined p n (t+h) z) ∪
      (range h).biUnion (fun i => (sentAt p (t+i)).biUnion (desc (h-1-i))) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_biUnion.mp hz
    rcases desc_cover p h t n y (hO y hy) z hzy with j | ⟨i, hi, x, sx, hx⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, j⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_range.mpr hi, ?_⟩)
      exact mem_biUnion.mpr ⟨x, mem_sentAt p sx, hx⟩
  have c1 : ((range h).biUnion (fun i => (sentAt p (t+i)).biUnion (desc (h-1-i)))).card ≤
      ∑ i ∈ range h, Fintype.card H * 2^(h-1-i) := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    refine card_biUnion_le.trans ?_
    calc ∑ x ∈ sentAt p (t+i), (desc (h-1-i) x).card ≤ ∑ x ∈ sentAt p (t+i), 2^(h-1-i) :=
          sum_le_sum fun x _ => card_desc _ _
      _ = (sentAt p (t+i)).card * 2^(h-1-i) := by rw [sum_const, smul_eq_mul]
      _ ≤ Fintype.card H * 2^(h-1-i) := Nat.mul_le_mul_right _ (card_sentAt p _)
  have g := geom h
  rw [← mul_sum] at c1
  have := (card_le_card sub).trans (card_union_le _ _)
  calc (O.biUnion (desc h)).card + Fintype.card H
      ≤ (univ.filter fun z => Joined p n (t+h) z).card +
          Fintype.card H * ∑ i ∈ range h, 2^(h-1-i) + Fintype.card H := by omega
    _ = (univ.filter fun z => Joined p n (t+h) z).card + Fintype.card H * 2^h := by
        rw [← g, mul_add, mul_one]; ring

/-- The cone bound with the known sites and caps `K`: at most `K (t+h) + q (2^h − 1)`. -/
theorem cone_known (O : Finset Site) (t h : ℕ) (th : t + h ≤ 46)
    (hO : ∀ y ∈ O, Joined p (46 - t) t y) (K : ℕ → ℕ) (hK : (Wave.known p (t+h)).card ≤ K (t+h)) :
    (O.biUnion (desc h)).card + Fintype.card H ≤ K (t+h) + Fintype.card H * 2^h := by
  have hO' : ∀ y ∈ O, Joined p ((46 - (t+h)) + h) t y := fun y hy => by
    rw [show 46 - (t+h) + h = 46 - t by omega]; exact hO y hy
  have c := cone_card p O t (46 - (t+h)) h hO'
  have e : (univ.filter fun z => Joined p (46 - (t+h)) (t+h) z) = Wave.known p (t+h) := rfl
  rw [e] at c
  omega

/-! ### Ordered distinct small sites -/

variable {ι : Type} [DecidableEq ι]

/-- The positive polynomial on ordered distinct sites of `S`, `k` of them. -/
def ordSum (w : ι → ℚ) : ℕ → Finset ι → ℚ
  | 0, _ => 1
  | k+1, S => ∑ x ∈ S, w x * ordSum w k (S.erase x)

/-- **Legality of `k′`.**  After `d` choices the occupied weight is still at least `λ − W d`. -/
theorem ordSum_ge (w : ι → ℚ) {W : ℚ} (W0 : 0 ≤ W) (w0 : ∀ x, 0 ≤ w x) (wW : ∀ x, w x ≤ W) :
    ∀ (k : ℕ) (S : Finset ι) (L : ℚ), L ≤ ∑ x ∈ S, w x → (k = 0 ∨ W * ((k : ℚ) - 1) ≤ L) →
      ∏ d ∈ range k, (L - W * d) ≤ ordSum w k S
  | 0, S, L, _, _ => by simp [ordSum]
  | k+1, S, L, hS, hk => by
    have hk' : W * k ≤ L := by
      rcases hk with h | h
      · exact absurd h (Nat.succ_ne_zero k)
      · push_cast at h; linarith
    have Q0 : 0 ≤ ∏ d ∈ range k, (L - W - W * d) := prod_nonneg fun d hd => by
      have : (d : ℚ) + 1 ≤ k := by exact_mod_cast (mem_range.mp hd)
      nlinarith
    have each : ∀ x ∈ S, ∏ d ∈ range k, (L - W - W * d) ≤ ordSum w k (S.erase x) := by
      intro x hx
      refine ordSum_ge w W0 w0 wW k (S.erase x) (L - W) ?_ ?_
      · have := sum_erase_add S w hx
        linarith [wW x]
      · rcases Nat.eq_zero_or_pos k with h | h
        · left; exact h
        · right
          have e : W * ((k : ℚ) - 1) = W * k - W := by ring
          rw [e]; linarith
    calc ∏ d ∈ range (k+1), (L - W * d) = (∏ d ∈ range k, (L - W - W * d)) * L := by
          rw [prod_range_succ']
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero]
          congr 1
          exact prod_congr rfl fun d _ => by ring
      _ ≤ (∏ d ∈ range k, (L - W - W * d)) * ∑ x ∈ S, w x := mul_le_mul_of_nonneg_left hS Q0
      _ = ∑ x ∈ S, w x * ∏ d ∈ range k, (L - W - W * d) := by rw [mul_sum]; ring_nf
      _ ≤ ∑ x ∈ S, w x * ordSum w k (S.erase x) :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (each x hx) (w0 x)
      _ = ordSum w (k+1) S := rfl

/-- The falling product `∏_{l<n} (r − l)₊`. -/
def fall (r : ℚ) (n : ℕ) : ℚ := ∏ l ∈ range n, max (r - l) 0

theorem fall_mono {r R : ℚ} (h : r ≤ R) (n : ℕ) : fall r n ≤ fall R n :=
  prod_le_prod (fun l _ => le_max_right _ _) fun l _ => max_le_max (by linarith) le_rfl

#print axioms desc_cover
#print axioms cone_card
#print axioms cone_known
#print axioms ordSum_ge
#print axioms fall_mono
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
