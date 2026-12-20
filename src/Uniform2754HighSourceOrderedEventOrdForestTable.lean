import Uniform2754HighSourceOrderedEventOrdForestMass

/-! The first-moment table uses a continuing root hit. In contrast, the
empty label in Sfix2 stops at the hit. All sites here are absolute. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace ForestMass
open Finset
open scoped Classical
noncomputable section
variable {q : ℚ} {r F a b : ℕ → ℚ} {roots : ℕ → Finset Site}

def entry (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (t : ℕ) (x : Site) (K : ℝ) : ℝ :=
  if x ∈ roots t then (1 + (a t : ℝ)) * K
  else if rootPartner (roots t) x then (1 + (b t : ℝ)) * K
  else K - 1

def replay (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site)
    (a b : ℕ → ℚ) : ℕ → Field
  | 0 => fun _ _ => 0
  | m+1 => fun t x =>
      entry roots a b t x (childProd q r F (replay q r F roots a b m) t x)

def table (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site)
    (a b : ℕ → ℚ) (N : ℕ) : Field :=
  fun t => replay q r F roots a b (N-t) t

theorem table_end (N : ℕ) (x : Site) : table q r F roots a b N N x = 0 := by
  simp [table,replay]

theorem table_step {N t : ℕ} (ht : t < N) (x : Site) :
    table q r F roots a b N t x =
      entry roots a b t x (childProd q r F (table q r F roots a b N) t x) := by
  unfold table
  rw [show N-t = N-(t+1)+1 by omega, replay]
  rfl

theorem table_nonneg (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (N t : ℕ) (x : Site) : 0 ≤ table q r F roots a b N t x := by
  unfold table
  generalize N-t = m
  induction m generalizing t x with
  | zero => exact le_rfl
  | succ m ih =>
    have hp : 0 ≤ (pp q r F t : ℝ) := by
      unfold pp
      exact_mod_cast ppq_nonneg hr t
    have hk : 1 ≤ childProd q r F (replay q r F roots a b m) t x :=
      by
        calc
          (1 : ℝ) = ∏ _c ∈ kids {x}, (1 : ℝ) := by simp
          _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one)
            (fun c _ => le_add_of_nonneg_right (mul_nonneg hp (ih _ c)))
    have h0 := zero_le_one.trans hk
    rw [replay]
    simp only [entry]
    split_ifs
    · exact mul_nonneg (add_nonneg zero_le_one (by exact_mod_cast ha t)) h0
    · exact mul_nonneg (add_nonneg zero_le_one (by exact_mod_cast hb t)) h0
    · exact sub_nonneg.mpr hk

def background (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site)
    (a b : ℕ → ℚ) (N : ℕ) : Field :=
  orph roots (bearing q r F roots b (table q r F roots a b N))

theorem background_nonneg (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (N t : ℕ) (x : Site) : 0 ≤ background q r F roots a b N t x :=
  orph_nonneg (bearing_nonneg hr hb (table_nonneg hr ha hb N)) t x

/-- Offset k denotes lineage length k+1. -/
def depth (roots : ℕ → Finset Site) (e : Field) : ℕ → ℕ → Site → ℝ
  | 0, _, _ => 0
  | t+1, 0, z => e t z * source roots t z
  | t+1, k+1, z => e t z * incoming (depth roots e t k) z

variable (roots : ℕ → Finset Site) (e : Field)

theorem incoming_sum (s : ℕ) (z : Site) :
    incoming (fun x => ∑ k ∈ range s, depth roots e s k x) z =
      ∑ k ∈ range s, incoming (depth roots e s k) z := by
  unfold incoming
  rw [sum_comm]

theorem mass_eq_sum (s : ℕ) (z : Site) :
    mass roots e s z = ∑ k ∈ range s, depth roots e s k z := by
  induction s generalizing z with
  | zero => simp [mass]
  | succ s ih =>
    rw [mass, funext ih, incoming_sum, sum_range_succ', mul_add, mul_sum, add_comm]
    simp only [depth]

theorem orph_eq_sum (s : ℕ) (z : Site) :
    orph roots e (s+1) z = ∑ k ∈ range s, depth roots e (s+1) (k+1) z := by
  rw [orph, funext (mass_eq_sum roots e s), incoming_sum, mul_sum]
  simp only [depth]

#print axioms table_step
#print axioms background_nonneg
#print axioms orph_eq_sum
end
end ForestMass
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
