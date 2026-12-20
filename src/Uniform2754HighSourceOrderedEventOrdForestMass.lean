import Uniform2754HighSourceOrderedEventOrdRec2
import Uniform2754HighSourceOrderedEventSites
import Uniform2754HighSourceOrderedEventOrdChainCoord

/-! First moments for the ordinary forest. Index a bearing by the departure
date s, so that its site lies at s+1. The empty potential is explicit
because the continuation at a root depends on the chosen forest. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace ForestMass
open Finset
open scoped Classical
noncomputable section

abbrev Field := ℕ → Site → ℝ

def childProd (q : ℚ) (r F : ℕ → ℚ) (E : Field) (s : ℕ) (x : Site) : ℝ :=
  ∏ c ∈ kids {x}, (1 + (pp q r F s : ℝ) * E (s+1) c)

def bearing (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site)
    (b : ℕ → ℚ) (E : Field) (s : ℕ) (z : Site) : ℝ :=
  if z ∈ roots (s+1) then 0 else
    (pp q r F s : ℝ) * (bumpS (b (s+1)) (roots (s+1)) z : ℝ) *
      childProd q r F E (s+1) z / (1 + (pp q r F s : ℝ) * E (s+1) z)

def empty2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site)
    (a b : ℕ → ℚ) (N : ℕ) : Field :=
  fun s x => (Sfix2 q r F roots a b ∅ N ∅ s x : ℝ)

variable {q : ℚ} {r F a b : ℕ → ℚ} {roots : ℕ → Finset Site} {E : Field}

theorem empty2_nonneg (hr : RatesOK q r F) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (N s : ℕ) (x : Site) : 0 ≤ empty2 q r F roots a b N s x := by
  unfold empty2
  exact_mod_cast Sfix2_nonneg hr roots ha hb ∅ N ∅ s x

theorem bearing_nonneg (hr : RatesOK q r F) (hb : ∀ s, 0 ≤ b s)
    (hE : ∀ s x, 0 ≤ E s x) (s : ℕ) (z : Site) :
    0 ≤ bearing q r F roots b E s z := by
  have hp (t : ℕ) : 0 ≤ (pp q r F t : ℝ) := by
    unfold pp
    exact_mod_cast ppq_nonneg hr t
  unfold bearing
  split
  · exact le_rfl
  refine div_nonneg (mul_nonneg (mul_nonneg (hp _) ?_) ?_)
    (add_nonneg zero_le_one (mul_nonneg (hp _) (hE _ _)))
  · exact_mod_cast bumpS_nonneg (hb (s+1)) (roots (s+1)) z
  · exact prod_nonneg fun c _ => add_nonneg zero_le_one (mul_nonneg (hp _) (hE _ c))

def source (roots : ℕ → Finset Site) (s : ℕ) (z : Site) : ℝ :=
  if z ∈ kids (roots s) then 1 else 0

def incoming (M : Site → ℝ) (z : Site) := ∑ x ∈ parents z, M x

def mass (roots : ℕ → Finset Site) (e : Field) : Field
  | 0, _ => 0
  | s+1, z => e s z * (source roots s z + incoming (mass roots e s) z)

/-- Only paths of length at least two. The direct root source enters
the total mass, but is accounted separately in siteAct. -/
def orph (roots : ℕ → Finset Site) (e : Field) : Field
  | 0, _ => 0
  | s+1, z => e s z * incoming (mass roots e s) z

variable {e : Field}

theorem mass_nonneg (he : ∀ s z, 0 ≤ e s z) (s : ℕ) (z : Site) :
    0 ≤ mass roots e s z := by
  induction s generalizing z with
  | zero => exact le_rfl
  | succ s ih =>
    rw [mass]
    refine mul_nonneg (he _ _) (add_nonneg ?_ (sum_nonneg fun x _ => ih x))
    unfold source
    split <;> norm_num

theorem orph_nonneg (he : ∀ s z, 0 ≤ e s z) (s : ℕ) (z : Site) :
    0 ≤ orph roots e s z := by
  cases s with
  | zero => exact le_rfl
  | succ s =>
    rw [orph]
    exact mul_nonneg (he _ _) (sum_nonneg fun x _ => mass_nonneg he _ x)

structure Upper (roots : ℕ → Finset Site) (e u M : Field) (n : ℕ) : Prop where
  init : ∀ x, 0 ≤ M 0 x
  factor : ∀ s ≤ n, ∀ z, e s z ≤ u s z
  step : ∀ s < n, ∀ z, u s z * (source roots s z + incoming (M s) z) ≤ M (s+1) z

variable {u M : Field} {n : ℕ}

theorem Upper.mass_le (H : Upper roots e u M n) (he : ∀ s z, 0 ≤ e s z)
    (s : ℕ) (hs : s ≤ n) (z : Site) : mass roots e s z ≤ M s z := by
  induction s generalizing z with
  | zero => exact H.init z
  | succ s ih =>
    rw [mass]
    refine le_trans ?_ (H.step s hs z)
    have hu := H.factor s (Nat.le_of_succ_le hs) z
    refine mul_le_mul hu (add_le_add_right ?_ _) ?_ ((he s z).trans hu)
    · exact sum_le_sum fun x _ => ih (Nat.le_of_succ_le hs) x
    · refine add_nonneg ?_ (sum_nonneg fun x _ => mass_nonneg he _ x)
      unfold source
      split <;> norm_num

theorem Upper.orph_le (H : Upper roots e u M n) (he : ∀ s z, 0 ≤ e s z)
    (z : Site) : orph roots e (n+1) z ≤ u n z * incoming (M n) z := by
  rw [orph]
  have hu := H.factor n le_rfl z
  exact mul_le_mul hu (sum_le_sum fun x _ => H.mass_le he n le_rfl x)
    (sum_nonneg fun x _ => mass_nonneg he _ x) ((he n z).trans hu)

theorem Upper.envelope (H : Upper roots e u M n) (he : ∀ s z, 0 ≤ e s z)
    {B kapt : ℝ} (hB : 0 ≤ B) (hk : 0 ≤ kapt)
    {env : ZMod 2049 → ℚ}
    (bound : ∀ z, u n z * incoming (M n) z * B * kapt ≤ (env (cc z) : ℝ))
    (z : Site) :
    0 ≤ orph roots e (n+1) z * B * kapt ∧
      orph roots e (n+1) z * B * kapt ≤ (env (cc z) : ℝ) :=
  ⟨mul_nonneg (mul_nonneg (orph_nonneg he _ _) hB) hk,
   (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (H.orph_le he z) hB) hk).trans
     (bound z)⟩

#print axioms Upper.envelope
#print axioms bearing_nonneg
#print axioms empty2_nonneg
#print axioms orph_nonneg
#print axioms Upper.orph_le
end
end ForestMass
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
