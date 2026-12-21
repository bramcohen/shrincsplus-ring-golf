import Uniform2754HighSourceOrderedEventOrdPinShared
import Uniform2754HighSourceOrderedEventOrdPinGateLayer

/-! Positive contraction for a window of shared pins. Each occupied site
retains direct-root priority. Other parent ties may be resolved freely.
All root legs may contribute singletons. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {R : ℕ → Slice} {E F : Field} {N n : ℕ} {b d : ℕ → ℚ} {r s : Pin → ℝ}

def gates (R : ℕ → Slice) (A : Finset Pin) : Gates where
  hidden i := i ∉ A
  legal t x c := x ∈ R t ∨ ∀ y, c ∈ kids {y} → y ∉ R t

def relaxed (R : ℕ → Slice) (F : Field) (N : ℕ) (A : Finset Pin) : ℝ :=
  (∏ t ∈ range N, ∏ x ∈ R t, ∏ c ∈ kids {x},
    (gates R A).tree R F X (N-(t+1)) t x c).coeff A

theorem tree_mono (G : Gates) (he : ∀ t x, 0 ≤ E t x) (hef : ∀ t x, E t x ≤ F t x)
    (m t : ℕ) (x c : Site) :
    G.tree R E X m t x c ≤ G.tree R F X m t x c := by
  induction m generalizing t x c with
  | zero => simp [Gates.tree]
  | succ m ih =>
    rw [Gates.tree, Gates.tree]
    unfold Gates.edge
    split
    · exact le_rfl
    have hn (y : Site) : 0 ≤ G.tree R E X m (t+1) c y := G.tree_nonneg he X_nonneg
    have hp := mul_nonneg (hn (step c false)) (hn (step c true))
    have hm := mul_le_mul (ih (t+1) c (step c false)) (ih (t+1) c (step c true))
      (hn _) ((hn _).trans (ih _ _ _))
    refine add_le_add le_rfl (mul_le_mul ?_ (add_le_add ?_ ?_) (add_nonneg ?_ ?_) ?_)
    · apply le_def.mpr
      intro A
      simp only [C_coeff]
      split <;> [exact hef _ _; exact le_rfl]
    · split <;> [exact activePart_mono hm; exact le_rfl]
    · split <;> [exact mul_le_mul_of_nonneg_left hm (X_nonneg _); exact le_rfl]
    · split <;> [exact activePart_nonneg hp; exact le_rfl]
    · split <;> [exact mul_nonneg (X_nonneg _) hp; exact le_rfl]
    · exact C_nonneg ((he _ _).trans (hef _ _))

theorem shared_le (he : ∀ t x, 0 ≤ E t x) (hef : ∀ t x, E t x ≤ F t x)
    (A : Finset Pin) : shared R E N A ≤ relaxed R F N A := by
  have ha : (gates R A).Admits R A :=
    ⟨fun _ h => h, fun _ _ _ h => h.imp_right And.left⟩
  unfold shared relaxed
  apply le_def.mp _ A
  refine (Gates.bundles_le he ha).trans ?_
  unfold Gates.forest
  have hn (t : ℕ) (x c : Site) :
      0 ≤ (gates R A).tree R E X (N-(t+1)) t x c := Gates.tree_nonneg _ he X_nonneg
  refine prod_le_prod (fun t _ => prod_nonneg fun x _ => prod_nonneg fun c _ =>
    cluster_nonneg (hn t x c)) fun t _ => ?_
  refine prod_le_prod (fun x _ => prod_nonneg fun c _ => cluster_nonneg (hn t x c)) fun x _ => ?_
  refine prod_le_prod (fun c _ => cluster_nonneg (hn t x c)) fun c _ => ?_
  refine le_trans ?_ (tree_mono _ he hef _ _ _ _)
  apply le_def.mpr
  intro U
  simp only [cluster]
  split <;> [exact coeff_nonneg (hn _ _ _) _; exact le_rfl]

theorem forced_mono (hb : ∀ t, 0 ≤ b t) (hbd : ∀ t, b t ≤ d t)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i) (A : Finset Pin) :
    forced R b r N n A ≤ forced R d s N n A := by
  refine prod_le_prod (fun i _ => sum_nonneg fun S _ => day_nonneg b r hb hr A i.val S)
    fun i _ => sum_le_sum fun S _ => ?_
  unfold dayWeight
  have hp (x : Site) : 0 ≤ (if (i.val,x) ∈ A then (1 : ℝ) else r (i.val,x)) := by
    split <;> [exact zero_le_one; exact hr _]
  refine prod_le_prod (fun x _ => mul_nonneg ?_ (hp x)) fun x _ => ?_
  · exact_mod_cast pow_nonneg (add_nonneg zero_le_one (hb i.val)) _
  refine mul_le_mul ?_ ?_ (hp x) ?_
  · exact_mod_cast pow_le_pow_left₀ (add_nonneg zero_le_one (hb i.val))
      (add_le_add_right (hbd i.val) 1) (if sh x ∈ S then 1 else 0)
  · split <;> [exact le_rfl; exact hrs _]
  · exact_mod_cast pow_nonneg (add_nonneg zero_le_one ((hb i.val).trans (hbd i.val))) _

/-- The empty configuration can always be charged exactly one before
applying any optional-date multiplier. -/
def mass (R : ℕ → Slice) (F : Field) (d : ℕ → ℚ) (s : Pin → ℝ)
    (N n : ℕ) (A : Finset Pin) : ℝ :=
  if A = ∅ then 1 else relaxed R F N A * forced R d s N n A

theorem window_bound {W : Finset Pin} {I : Finset (Family N)}
    (he : ∀ t x, 0 ≤ E t x) (hef : ∀ t x, E t x ≤ F t x)
    (hb : ∀ t, 0 ≤ b t) (hbd : ∀ t, b t ≤ d t)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i) :
    1 + (∑ A ∈ (clusters I).filter (· ⊆ W),
      shared R E N A * forced R b r N n A) ≤
    ∑ A ∈ W.powerset, mass R F d s N n A := by
  let T := (clusters I).filter (· ⊆ W)
  have hne (A) (ha : A ∈ T) : A ≠ ∅ := by
    have h := (mem_filter.mp (mem_filter.mp ha).1).2
    rintro rfl
    simp at h
  have hn (A) : 0 ≤ shared R E N A := coeff_nonneg (zeroBundles_nonneg he) A
  have hf (A) : 0 ≤ forced R b r N n A :=
    prod_nonneg fun i _ => sum_nonneg fun S _ => day_nonneg b r hb hr A i.val S
  have hm (A) := shared_le (R := R) (N := N) he hef A
  have hg (A) := forced_mono (R := R) (N := N) (n := n) hb hbd hr hrs A
  calc
    _ ≤ ∑ A ∈ insert ∅ T, mass R F d s N n A := by
      rw [sum_insert (fun h => hne ∅ h rfl)]
      refine add_le_add (by simp [mass]) (sum_le_sum fun A ha => ?_)
      rw [mass, if_neg (hne A ha)]
      exact mul_le_mul (hm A) (hg A) (hf A) ((hn A).trans (hm A))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro A ha
        rcases mem_insert.mp ha with rfl | ha
        · simp
        exact mem_powerset.mpr (mem_filter.mp ha).2
      · intro A _ _
        unfold mass
        split
        · exact zero_le_one
        exact mul_nonneg ((hn A).trans (hm A)) ((hf A).trans (hg A))

/-- An elimination step. The factors collected in g have no dependence
on the eliminated coordinate. The replacement table may round upward. -/
theorem eliminate {α β : Type} (S : Finset α) (T : Finset β)
    (f : α → β → ℝ) (g h : α → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i)
    (hh : ∀ i ∈ S, ∑ j ∈ T, f i j ≤ h i) :
    (∑ i ∈ S, ∑ j ∈ T, f i j * g i) ≤ ∑ i ∈ S, h i * g i := by
  apply sum_le_sum
  intro i hi
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hh i hi) (hg i hi)

#print axioms window_bound
#print axioms eliminate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
