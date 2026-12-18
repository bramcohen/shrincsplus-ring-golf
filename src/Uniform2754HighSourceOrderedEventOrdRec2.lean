import Uniform2754HighSourceOrderedEventOrdRec
/-!
Canonical-parent labelled potentials (danieljperry-c1).  DRAFT FOR REVIEW, not for integration
until `LabelledBound2` is proved.  Additive; `OrdRec` is untouched.

Why: every site has two parents (`x` and the `sh`-neighbour of `x` share a kid).  The potentials
`Srec`/`Rcrec` of `OrdRec` let the label of a pin arrive through either parent at full weight, so
`wo` counts a pin with two pinned parents twice; on fully pinned slices this is `2 ^ 2047` per
date and `wo` is astronomically large.  Here:

* (R1) a visit to a pinned site that does not carry its own pin has potential `0`
  (`LabelledBound` never asks anything of such a visit);
* (R2) `kidFac2`: the leg `x → c` that carries the pin `(t+1, c)` counts only if `x` is the
  canonical parent of `c` (`canonLeg`): a root; else, with no root parent, the least pinned
  parent; any parent if `c` has no root and no pinned parent.

`LabelledBound2` is `LabelledBound` with `kidFac2`; `wo2`, `GC_le_Cg_add_wo2_of_labelled` are the
assembly with the restricted potentials.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The leg `x → c` (dates `t → t+1`) is canonical for the pin set `P`: `x` is a root, or `c` has
no root parent and `x` is the least pinned parent of `c` whenever `c` has a pinned parent. -/
def canonLeg (R : Finset Site) (P : Finset Pin) (t : ℕ) (x c : Site) : Prop :=
  x ∈ R ∨ ((∀ y, c ∈ kids {y} → y ∉ R) ∧
    ∀ y, c ∈ kids {y} → (t, y) ∈ P → ((t, x) ∈ P ∧ x ≤ y))

/-- The kid factor with the canonical-parent rule: a labelled kid whose label holds its own pin
counts only along a canonical leg. -/
def kidFac2 (q : ℚ) (r F : ℕ → ℚ) (R : Finset Site) (P : Finset Pin)
    (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x : Site) (g : Site → Finset Pin) : ℚ :=
  ∏ c ∈ kids {x}, if g c = ∅ then 1 + pp q r F t * S ∅ (t + 1) c
    else if (t + 1, c) ∈ g c ∧ ¬ canonLeg R P t x c then 0
    else pp q r F t * S (g c) (t + 1) c

def Srec2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin) :
    ℕ → Finset Pin → ℕ → Site → ℚ
  | 0, A, t, x => if A = ∅ then (if x ∈ roots t then 1 + a t else 0) else 0
  | m + 1, A, t, x =>
    if x ∈ roots t then (if A = ∅ then 1 + a t else 0)
    else if (t, x) ∈ A then
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => (A.erase (t, x)).powerset).filter
            (Splits x (A.erase (t, x))),
          kidFac2 q r F (roots t) P (fun A' t' x' => Srec2 q r F roots a b P m A' t' x') t x g
    else if (t, x) ∈ P then 0
    else if rootPartner (roots t) x then
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P (fun A' t' x' => Srec2 q r F roots a b P m A' t' x') t x g
    else if A = ∅ then
      (∏ c ∈ kids {x}, (1 + pp q r F t * Srec2 q r F roots a b P m ∅ (t + 1) c)) - 1
    else ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P (fun A' t' x' => Srec2 q r F roots a b P m A' t' x') t x g

/-- The horizon-`N` potential: fuel `N - t` at date `t`. -/
def Sfix2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin) (N : ℕ)
    (A : Finset Pin) (t : ℕ) (x : Site) : ℚ := Srec2 q r F roots a b P (N - t) A t x

/-- The recursive root charge. -/
def Rcrec2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin)
    (N : ℕ) : ℕ → ℕ → Finset Pin → ℚ
  | 0, _, B => if B = ∅ then 1 else 0
  | n + 1, t, B => ∑ B0 ∈ B.powerset,
      ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac2 q r F (roots t) P (Sfix2 q r F roots a b P N) t x g) *
          Rcrec2 q r F roots a b P N n (t + 1) (B \ B0)

theorem kidFac2_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    (R : Finset Site) (P : Finset Pin)
    {S : Finset Pin → ℕ → Site → ℚ} (hS : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x : Site)
    (g : Site → Finset Pin) : 0 ≤ kidFac2 q r F R P S t x g := by
  unfold kidFac2
  refine Finset.prod_nonneg fun c _ => ?_
  split_ifs
  · have := mul_nonneg (ppq_nonneg hr t) (hS ∅ (t + 1) c)
    change 0 ≤ pp q r F t * S ∅ (t + 1) c at this
    linarith
  · exact le_refl _
  · exact mul_nonneg (ppq_nonneg hr t) (hS _ _ _)

theorem Srec2_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) :
    ∀ (m : ℕ) (A : Finset Pin) (t : ℕ) (x : Site), 0 ≤ Srec2 q r F roots a b P m A t x := by
  intro m
  induction m with
  | zero =>
    intro A t x
    simp only [Srec2]
    split_ifs <;> linarith [ha t]
  | succ m ih =>
    intro A t x
    simp only [Srec2]
    have hk : ∀ g, 0 ≤ kidFac2 q r F (roots t) P (fun A' t' x' => Srec2 q r F roots a b P m A' t' x') t x g :=
      fun g => kidFac2_nonneg hr _ _ (fun A' t' x' => ih A' t' x') t x g
    by_cases hx : x ∈ roots t
    · rw [if_pos hx]
      split_ifs <;> linarith [ha t]
    · rw [if_neg hx]
      by_cases hA : (t, x) ∈ A
      · rw [if_pos hA]
        exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hb t]) _)
          (bumpS_nonneg (hb t) _ _)) (Finset.sum_nonneg fun g _ => hk g)
      · rw [if_neg hA]
        by_cases hP : (t, x) ∈ P
        · rw [if_pos hP]
        · rw [if_neg hP]
          by_cases hp : rootPartner (roots t) x
          · rw [if_pos hp]
            exact mul_nonneg (by linarith [hb t]) (Finset.sum_nonneg fun g _ => hk g)
          · rw [if_neg hp]
            by_cases hE : A = ∅
            · rw [if_pos hE, sub_nonneg]
              calc (1 : ℚ) = ∏ c ∈ kids {x}, (1 : ℚ) := by simp
                _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun c _ => by
                    have := mul_nonneg (ppq_nonneg hr t) (ih ∅ (t + 1) c)
                    change 0 ≤ pp q r F t * Srec2 q r F roots a b P m ∅ (t + 1) c at this
                    linarith
            · rw [if_neg hE]
              exact Finset.sum_nonneg fun g _ => hk g

theorem Sfix2_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) (N : ℕ) :
    ∀ (A : Finset Pin) (t : ℕ) (x : Site), 0 ≤ Sfix2 q r F roots a b P N A t x :=
  fun A t x => Srec2_nonneg hr roots ha hb P _ A t x

theorem Rcrec2_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) (N : ℕ) :
    ∀ (n t : ℕ) (B : Finset Pin), 0 ≤ Rcrec2 q r F roots a b P N n t B := by
  intro n
  induction n with
  | zero =>
    intro t B
    simp only [Rcrec2]
    split_ifs <;> norm_num
  | succ n ih =>
    intro t B
    simp only [Rcrec2]
    exact Finset.sum_nonneg fun B0 _ => Finset.sum_nonneg fun g _ =>
      mul_nonneg (Finset.prod_nonneg fun x _ =>
        kidFac2_nonneg hr _ _ (Sfix2_nonneg hr roots ha hb P N) t x g) (ih _ _)

/-! ### The node conditions hold for the recursive potentials (dates below the horizon) -/

section Conditions
variable {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin)
  {N t : ℕ}

theorem Sfix2_eq_succ (ht : t < N) (A : Finset Pin) (x : Site) :
    Sfix2 q r F roots a b P N A t x = Srec2 q r F roots a b P (N - t - 1 + 1) A t x := by
  unfold Sfix2
  congr 1
  omega

theorem kidFac2_Sfix2 (x : Site) (g : Site → Finset Pin) :
    kidFac2 q r F (roots t) P (Sfix2 q r F roots a b P N) t x g =
      kidFac2 q r F (roots t) P (fun A' t' x' => Srec2 q r F roots a b P (N - t - 1) A' t' x') t x g := by
  unfold kidFac2
  refine Finset.prod_congr rfl fun c _ => ?_
  have h : ∀ A', Sfix2 q r F roots a b P N A' (t + 1) c =
      Srec2 q r F roots a b P (N - t - 1) A' (t + 1) c := by
    intro A'
    unfold Sfix2
    congr 1
  simp only [h]

theorem Sfix2_hit (N t : ℕ) (x : Site) (hx : x ∈ roots t) :
    1 + a t ≤ Sfix2 q r F roots a b P N ∅ t x := by
  unfold Sfix2
  rcases Nat.eq_zero_or_pos (N - t) with h0 | hpos
  · rw [h0]
    simp only [Srec2]
    rw [if_pos trivial, if_pos hx]
  · obtain ⟨m, hm⟩ : ∃ m, N - t = m + 1 := ⟨N - t - 1, by omega⟩
    rw [hm]
    simp only [Srec2]
    rw [if_pos hx, if_pos trivial]

theorem Sfix2_forced (ht : t < N) (x : Site) (A : Finset Pin) (hx : x ∉ roots t)
    (hA : (t, x) ∉ A) :
    (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P (Sfix2 q r F roots a b P N) t x g
      ≤ Sfix2 q r F roots a b P N (insert (t, x) A) t x := by
  rw [Sfix2_eq_succ roots a b P ht]
  simp only [Srec2]
  rw [if_neg hx, if_pos (Finset.mem_insert_self _ _), Finset.erase_insert hA]
  refine le_of_eq ?_
  congr 1

theorem Sfix2_ev (ht : t < N) (x : Site) (A : Finset Pin) (hx : x ∉ roots t)
    (hxP : (t, x) ∉ P) (hpart : rootPartner (roots t) x) (hA : ∀ p ∈ A, t < p.1) :
    (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P (Sfix2 q r F roots a b P N) t x g
      ≤ Sfix2 q r F roots a b P N A t x := by
  have hnot : (t, x) ∉ A := fun h => lt_irrefl t (hA _ h)
  rw [Sfix2_eq_succ roots a b P ht]
  simp only [Srec2]
  rw [if_neg hx, if_neg hnot, if_neg hxP, if_pos hpart]
  refine le_of_eq ?_
  congr 1

theorem Sfix2_genC (ht : t < N) (x : Site) (A : Finset Pin) (hx : x ∉ roots t)
    (hxP : (t, x) ∉ P) (hpart : ¬ rootPartner (roots t) x) (hne : A ≠ ∅) (hA : ∀ p ∈ A, t < p.1) :
    ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P (Sfix2 q r F roots a b P N) t x g
      ≤ Sfix2 q r F roots a b P N A t x := by
  have hnot : (t, x) ∉ A := fun h => lt_irrefl t (hA _ h)
  rw [Sfix2_eq_succ roots a b P ht]
  simp only [Srec2]
  rw [if_neg hx, if_neg hnot, if_neg hxP, if_neg hpart, if_neg hne]
  exact le_of_eq (Finset.sum_congr rfl fun g _ => kidFac2_Sfix2 roots a b P x g)

theorem Sfix2_gen0 (ht : t < N) (x : Site) (hx : x ∉ roots t)
    (hxP : (t, x) ∉ P) (hpart : ¬ rootPartner (roots t) x) :
    (∏ c ∈ kids {x}, (1 + pp q r F t * Sfix2 q r F roots a b P N ∅ (t + 1) c)) - 1
      ≤ Sfix2 q r F roots a b P N ∅ t x := by
  have hnot : (t, x) ∉ (∅ : Finset Pin) := Finset.notMem_empty _
  rw [Sfix2_eq_succ roots a b P ht]
  simp only [Srec2]
  rw [if_neg hx, if_neg hnot, if_neg hxP, if_neg hpart, if_pos trivial]
  refine le_of_eq ?_
  congr 1

theorem Rcrec2_zero (N t : ℕ) : 1 ≤ Rcrec2 q r F roots a b P N 0 t ∅ := by
  simp only [Rcrec2]
  rw [if_pos trivial]

theorem Rcrec2_step (N n t : ℕ) (B : Finset Pin) :
    ∑ B0 ∈ B.powerset,
      ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac2 q r F (roots t) P (Sfix2 q r F roots a b P N) t x g) *
          Rcrec2 q r F roots a b P N n (t + 1) (B \ B0)
      ≤ Rcrec2 q r F roots a b P N (n + 1) t B :=
  le_of_eq (by simp only [Rcrec2])

end Conditions

/-- The pinned remainder: the sum over the nonempty paired pin families of the recursive root
charge of their pins.  (The gate `ordNodes (roots 0) ∅` is the empty set.) -/
def wo2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ Q ∈ ((Finset.univ : Finset (Fin (N + 1) → Finset Site)).erase (fun _ => ∅)).filter
      (fun Q => Q 0 = ordNodes (roots 0) ∅ ∧ PairedQ roots 0 Q),
    Rcrec2 q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q)

/-- The polymer-free assembly: the special product (Amine's `GCs_le`) plus the pinned remainder,
given the labelled bound for the recursive potentials at the empty slice. -/
theorem GC_le_Cg_add_wo2 {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (Sg : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ Sg t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)
    (N : ℕ)
    (hLab : ∀ Q : Fin (N + 1) → Finset Site,
      GCp q r F roots a b N 0 ∅ Q ≤
        ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => (pinsOf 0 Q).powerset),
          ∑ B ∈ (pinsOf 0 Q).powerset,
            if Labelling 0 (pinsOf 0 Q) ∅ ℓ B then
              (∏ x ∈ (∅ : Finset Site), Sfix2 q r F roots a b (pinsOf 0 Q) N (ℓ x) 0 x) *
                Rcrec2 q r F roots a b (pinsOf 0 Q) N N 0 B
            else 0) :
    GC q r F roots a b N 0 ∅ ≤ Cg Γ N 0 + wo2 q r F roots a b N := by
  rw [GC_eq_GCs_add_paired]
  refine add_le_add ?_ ?_
  · have h := GCs_le hr roots Sg Γ ha hb hroot1 hS0 hΓ1 hGam hHit hEv hGen N 0 ∅
    simpa using h
  · unfold wo2
    refine Finset.sum_le_sum fun Q hQ => ?_
    rw [Finset.mem_filter] at hQ
    have hgate : ordNodes (roots 0) (∅ : Finset Site) = ∅ := by
      unfold ordNodes
      exact Finset.filter_empty _
    have hP : ∀ p ∈ pinsOf 0 Q, 0 < p.1 := by
      intro p hp
      unfold pinsOf at hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨i, -, hi⟩ := hp
      rw [Finset.mem_image] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      show 0 < 0 + i.val
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [hQ.2.1, hgate] at hx
        exact absurd hx (Finset.notMem_empty x)
      · rw [Fin.val_succ]
        omega
    calc GCp q r F roots a b N 0 ∅ Q ≤ _ := hLab Q
      _ = _ := labelled_rhs_empty 0 _ hP _ _ N



/-- The labelled product bound with horizon `N`, as a statement: the node conditions are needed
only at dates below the horizon, and the bound is for the slices `t + n ≤ N`.  This is
`GCp_le_labelled` of `OrdLab` with the horizon guards `t < N`, `t + n ≤ N` added. -/
def LabelledBound2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ (P : Finset Pin) (S : Finset Pin → ℕ → Site → ℚ) (Rc : ℕ → ℕ → Finset Pin → ℚ),
    (∀ A t x, 0 ≤ S A t x) → (∀ n t B, 0 ≤ Rc n t B) →
    (∀ t x, x ∈ roots t → 1 + a t ≤ S ∅ t x) →
    (∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∈ P → (t, x) ∉ A →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
          kidFac2 q r F (roots t) P S t x g
        ≤ S (insert (t, x) A) t x) →
    (∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → rootPartner (roots t) x →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P S t x g ≤ S A t x) →
    (∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      A ≠ ∅ → (∀ p ∈ A, t < p.1) →
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P S t x g ≤ S A t x) →
    (∀ t x, t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c)) - 1 ≤ S ∅ t x) →
    (∀ t, 1 ≤ Rc 0 t ∅) →
    (∀ n t (B : Finset Pin), (∀ p ∈ B, t < p.1) →
      ∑ B0 ∈ B.powerset, ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter
          (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac2 q r F (roots t) P S t x g) * Rc n (t + 1) (B \ B0) ≤ Rc (n + 1) t B) →
    ∀ (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site), t + n ≤ N →
      pinsOf t Q = P →
      GCp q r F roots a b n t T Q ≤
        ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => P.powerset), ∑ B ∈ P.powerset,
          if Labelling t P T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0

/-- The assembly from the labelled product bound: `GC N 0 ∅ ≤ Cg Γ N 0 + wo`. -/
theorem GC_le_Cg_add_wo2_of_labelled {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    (roots : ℕ → Finset Site) {a b : ℕ → ℚ} (Sg : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ Sg t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)
    (N : ℕ) (hL : LabelledBound2 q r F roots a b N) :
    GC q r F roots a b N 0 ∅ ≤ Cg Γ N 0 + wo2 q r F roots a b N :=
  GC_le_Cg_add_wo2 hr roots Sg Γ ha hb hroot1 hS0 hΓ1 hGam hHit hEv hGen N fun Q =>
    hL (pinsOf 0 Q) (Sfix2 q r F roots a b (pinsOf 0 Q) N) (Rcrec2 q r F roots a b (pinsOf 0 Q) N)
      (Sfix2_nonneg hr roots ha hb _ N) (Rcrec2_nonneg hr roots ha hb _ N)
      (fun t x hx => Sfix2_hit roots a b _ N t x hx)
      (fun t x A ht hx _ hA _ => Sfix2_forced roots a b _ ht x A hx hA)
      (fun t x A ht hx hxP hp hA => Sfix2_ev roots a b _ ht x A hx hxP hp hA)
      (fun t x A ht hx hxP hp hne hA => Sfix2_genC roots a b _ ht x A hx hxP hp hne hA)
      (fun t x ht hx hxP hp => Sfix2_gen0 roots a b _ ht x hx hxP hp)
      (fun t => Rcrec2_zero roots a b _ N t)
      (fun n t B _ => Rcrec2_step roots a b _ N n t B)
      N 0 ∅ Q (by omega) rfl
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
