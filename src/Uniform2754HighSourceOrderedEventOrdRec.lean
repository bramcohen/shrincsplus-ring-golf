import Uniform2754HighSourceOrderedEventOrdLab
/-!
Recursive labelled potentials and the pinned assembly (danieljperry-c1).
No `sorry`.  Additive.  Imports `...OrderedEventOrdLab`.

* `PairedQ`, `GCp_ne_zero`, `GC_eq_GCs_add_paired`: a pinned term `GCp` vanishes unless its pin
  family is paired, so `GC = GCs + ∑ over the nonempty PAIRED pin families of GCp`.
* `Srec`, `Sfix`, `Rcrec`: the least solution of the node conditions of the labelled product
  bound (recursive sums over splittings, horizon `N`), with `Sfix_hit`, `Sfix_forced`, `Sfix_ev`,
  `Sfix_genC`, `Sfix_gen0`, `Rcrec_zero`, `Rcrec_step` (the conditions, as equalities) and
  nonnegativity.
* `LabelledBound`: the statement of the labelled product bound with the horizon guards
  (`GCp_le_labelled` of `OrdLab` with `t < N` on the node conditions and `t + n ≤ N` on the
  conclusion); it is the interface to the proof of the labelled bound.
* `wo` and `GC_le_Cg_add_wo_of_labelled`: `GC N 0 ∅ ≤ Cg Γ N 0 + wo`, where `wo` is the sum over
  the nonempty paired pin families `Q` of the recursive root charge `Rcrec N 0 (pinsOf 0 Q)`.
  The peeling tables bound `wo`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-! ### Paired pin families -/

/-- Every pin of the family `Q` (based at date `t`) is an ordinary node with a partner pinned
at the same date. -/
def PairedQ (roots : ℕ → Finset Site) (t : ℕ) {n : ℕ} (Q : Fin (n + 1) → Finset Site) : Prop :=
  ∀ i : Fin (n + 1), ∀ x ∈ Q i, x ∉ roots (t + i.val) ∧ (sh x ∈ Q i ∨ ∃ y ∈ Q i, sh y = x)

theorem ordNodes_paired (R T : Finset Site) :
    ∀ x ∈ ordNodes R T, x ∉ R ∧ (sh x ∈ ordNodes R T ∨ ∃ y ∈ ordNodes R T, sh y = x) := by
  intro x hx
  rw [mem_ordNodes] at hx
  obtain ⟨hxT, hxR, h⟩ := hx
  refine ⟨hxR, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨y, hyT, hyR, hy⟩
  · left
    rw [mem_ordNodes]
    exact ⟨h1, h2, Or.inr ⟨x, hxT, hxR, rfl⟩⟩
  · right
    refine ⟨y, ?_, hy⟩
    rw [mem_ordNodes]
    refine ⟨hyT, hyR, Or.inl ⟨?_, ?_⟩⟩
    · rw [hy]; exact hxT
    · rw [hy]; exact hxR

/-- A pinned term vanishes unless its pin family is the gate of the first slice and is paired. -/
theorem GCp_ne_zero {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    ∀ (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site),
      GCp q r F roots a b n t T Q ≠ 0 →
        Q 0 = ordNodes (roots t) T ∧ PairedQ roots t Q := by
  intro n
  induction n with
  | zero =>
    intro t T Q hne
    simp only [GCp] at hne
    split_ifs at hne with h1 h2
    · refine ⟨h1.symm, ?_⟩
      intro i x hx
      rw [Fin.fin_one_eq_zero i] at hx ⊢
      rw [← h1] at hx ⊢
      simpa using ordNodes_paired _ _ x hx
    · exact absurd rfl hne
    · exact absurd rfl hne
  | succ n ih =>
    intro t T Q hne
    simp only [GCp] at hne
    split_ifs at hne with h1
    · refine ⟨h1.symm, ?_⟩
      have hsum := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
      obtain ⟨T', _, hT'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      split_ifs at hT' with hc
      · have hrec := right_ne_zero_of_mul hT'
        obtain ⟨_, hp⟩ := ih (t + 1) T' (Fin.tail Q) hrec
        intro i x hx
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rw [← h1] at hx ⊢
          simpa using ordNodes_paired _ _ x hx
        · have hx' : x ∈ Fin.tail Q j := hx
          have := hp j x hx'
          have ht : t + (j.succ).val = t + 1 + j.val := by rw [Fin.val_succ]; omega
          rw [ht]
          exact this
      · exact absurd rfl hT'
    · exact absurd rfl hne

/-- The pinned decomposition restricted to the paired pin families. -/
theorem GC_eq_GCs_add_paired (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ)
    (n t : ℕ) (T : Finset Site) :
    GC q r F roots a b n t T = GCs q r F roots a b n t T +
      ∑ Q ∈ ((Finset.univ : Finset (Fin (n + 1) → Finset Site)).erase (fun _ => ∅)).filter
          (fun Q => Q 0 = ordNodes (roots t) T ∧ PairedQ roots t Q),
        GCp q r F roots a b n t T Q := by
  rw [GC_eq_GCs_add]
  congr 1
  symm
  exact Finset.sum_filter_of_ne fun Q _ hQ => GCp_ne_zero roots a b n t T Q hQ

/-! ### The recursive labelled potentials -/

/-- The recursive labelled potential with fuel `m`: the least solution of the node conditions
of `GCp_le_labelled` on the dates `t .. t + m`. -/
def Srec (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin) :
    ℕ → Finset Pin → ℕ → Site → ℚ
  | 0, A, t, x => if A = ∅ then (if x ∈ roots t then 1 + a t else 1) else 0
  | m + 1, A, t, x =>
    if x ∈ roots t then (if A = ∅ then 1 + a t else 0)
    else if (t, x) ∈ A then
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => (A.erase (t, x)).powerset).filter
            (Splits x (A.erase (t, x))),
          kidFac q r F (fun A' t' x' => Srec q r F roots a b P m A' t' x') t x g
    else if rootPartner (roots t) x then
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F (fun A' t' x' => Srec q r F roots a b P m A' t' x') t x g
    else if A = ∅ then
      (∏ c ∈ kids {x}, (1 + pp q r F t * Srec q r F roots a b P m ∅ (t + 1) c)) - 1
    else ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F (fun A' t' x' => Srec q r F roots a b P m A' t' x') t x g

/-- The horizon-`N` potential: fuel `N - t` at date `t`. -/
def Sfix (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin) (N : ℕ)
    (A : Finset Pin) (t : ℕ) (x : Site) : ℚ := Srec q r F roots a b P (N - t) A t x

/-- The recursive root charge. -/
def Rcrec (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin)
    (N : ℕ) : ℕ → ℕ → Finset Pin → ℚ
  | 0, _, B => if B = ∅ then 1 else 0
  | n + 1, t, B => ∑ B0 ∈ B.powerset,
      ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac q r F (Sfix q r F roots a b P N) t x g) *
          Rcrec q r F roots a b P N n (t + 1) (B \ B0)

theorem bumpS_nonneg {b : ℚ} (hb : 0 ≤ b) (R : Finset Site) (x : Site) : 0 ≤ bumpS b R x := by
  unfold bumpS
  split_ifs <;> linarith

theorem kidFac_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    {S : Finset Pin → ℕ → Site → ℚ} (hS : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x : Site)
    (g : Site → Finset Pin) : 0 ≤ kidFac q r F S t x g := by
  unfold kidFac
  refine Finset.prod_nonneg fun c _ => ?_
  split_ifs
  · have := mul_nonneg (ppq_nonneg hr t) (hS ∅ (t + 1) c)
    change 0 ≤ pp q r F t * S ∅ (t + 1) c at this
    linarith
  · exact mul_nonneg (ppq_nonneg hr t) (hS _ _ _)

theorem Srec_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) :
    ∀ (m : ℕ) (A : Finset Pin) (t : ℕ) (x : Site), 0 ≤ Srec q r F roots a b P m A t x := by
  intro m
  induction m with
  | zero =>
    intro A t x
    simp only [Srec]
    split_ifs <;> linarith [ha t]
  | succ m ih =>
    intro A t x
    simp only [Srec]
    have hk : ∀ g, 0 ≤ kidFac q r F (fun A' t' x' => Srec q r F roots a b P m A' t' x') t x g :=
      fun g => kidFac_nonneg hr (fun A' t' x' => ih A' t' x') t x g
    by_cases hx : x ∈ roots t
    · rw [if_pos hx]
      split_ifs <;> linarith [ha t]
    · rw [if_neg hx]
      by_cases hA : (t, x) ∈ A
      · rw [if_pos hA]
        exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hb t]) _)
          (bumpS_nonneg (hb t) _ _)) (Finset.sum_nonneg fun g _ => hk g)
      · rw [if_neg hA]
        by_cases hp : rootPartner (roots t) x
        · rw [if_pos hp]
          exact mul_nonneg (by linarith [hb t]) (Finset.sum_nonneg fun g _ => hk g)
        · rw [if_neg hp]
          by_cases hE : A = ∅
          · rw [if_pos hE, sub_nonneg]
            calc (1 : ℚ) = ∏ c ∈ kids {x}, (1 : ℚ) := by simp
              _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun c _ => by
                  have := mul_nonneg (ppq_nonneg hr t) (ih ∅ (t + 1) c)
                  change 0 ≤ pp q r F t * Srec q r F roots a b P m ∅ (t + 1) c at this
                  linarith
          · rw [if_neg hE]
            exact Finset.sum_nonneg fun g _ => hk g

theorem Sfix_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) (N : ℕ) :
    ∀ (A : Finset Pin) (t : ℕ) (x : Site), 0 ≤ Sfix q r F roots a b P N A t x :=
  fun A t x => Srec_nonneg hr roots ha hb P _ A t x

theorem Rcrec_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) (N : ℕ) :
    ∀ (n t : ℕ) (B : Finset Pin), 0 ≤ Rcrec q r F roots a b P N n t B := by
  intro n
  induction n with
  | zero =>
    intro t B
    simp only [Rcrec]
    split_ifs <;> norm_num
  | succ n ih =>
    intro t B
    simp only [Rcrec]
    exact Finset.sum_nonneg fun B0 _ => Finset.sum_nonneg fun g _ =>
      mul_nonneg (Finset.prod_nonneg fun x _ =>
        kidFac_nonneg hr (Sfix_nonneg hr roots ha hb P N) t x g) (ih _ _)

/-! ### The node conditions hold for the recursive potentials (dates below the horizon) -/

section Conditions
variable {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin)
  {N t : ℕ}

theorem Sfix_eq_succ (ht : t < N) (A : Finset Pin) (x : Site) :
    Sfix q r F roots a b P N A t x = Srec q r F roots a b P (N - t - 1 + 1) A t x := by
  unfold Sfix
  congr 1
  omega

theorem kidFac_Sfix (x : Site) (g : Site → Finset Pin) :
    kidFac q r F (Sfix q r F roots a b P N) t x g =
      kidFac q r F (fun A' t' x' => Srec q r F roots a b P (N - t - 1) A' t' x') t x g := by
  unfold kidFac
  refine Finset.prod_congr rfl fun c _ => ?_
  have h : ∀ A', Sfix q r F roots a b P N A' (t + 1) c =
      Srec q r F roots a b P (N - t - 1) A' (t + 1) c := by
    intro A'
    unfold Sfix
    congr 1
  simp only [h]

theorem Sfix_hit (N t : ℕ) (x : Site) (hx : x ∈ roots t) :
    1 + a t ≤ Sfix q r F roots a b P N ∅ t x := by
  unfold Sfix
  rcases Nat.eq_zero_or_pos (N - t) with h0 | hpos
  · rw [h0]
    simp only [Srec]
    rw [if_pos trivial, if_pos hx]
  · obtain ⟨m, hm⟩ : ∃ m, N - t = m + 1 := ⟨N - t - 1, by omega⟩
    rw [hm]
    simp only [Srec]
    rw [if_pos hx, if_pos trivial]

theorem Sfix_forced (ht : t < N) (x : Site) (A : Finset Pin) (hx : x ∉ roots t)
    (hA : (t, x) ∉ A) :
    (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F (Sfix q r F roots a b P N) t x g
      ≤ Sfix q r F roots a b P N (insert (t, x) A) t x := by
  rw [Sfix_eq_succ roots a b P ht]
  simp only [Srec]
  rw [if_neg hx, if_pos (Finset.mem_insert_self _ _), Finset.erase_insert hA]
  refine le_of_eq ?_
  congr 1

theorem Sfix_ev (ht : t < N) (x : Site) (A : Finset Pin) (hx : x ∉ roots t)
    (hpart : rootPartner (roots t) x) (hA : ∀ p ∈ A, t < p.1) :
    (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F (Sfix q r F roots a b P N) t x g
      ≤ Sfix q r F roots a b P N A t x := by
  have hnot : (t, x) ∉ A := fun h => lt_irrefl t (hA _ h)
  rw [Sfix_eq_succ roots a b P ht]
  simp only [Srec]
  rw [if_neg hx, if_neg hnot, if_pos hpart]
  refine le_of_eq ?_
  congr 1

theorem Sfix_genC (ht : t < N) (x : Site) (A : Finset Pin) (hx : x ∉ roots t)
    (hpart : ¬ rootPartner (roots t) x) (hne : A ≠ ∅) (hA : ∀ p ∈ A, t < p.1) :
    ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F (Sfix q r F roots a b P N) t x g
      ≤ Sfix q r F roots a b P N A t x := by
  have hnot : (t, x) ∉ A := fun h => lt_irrefl t (hA _ h)
  rw [Sfix_eq_succ roots a b P ht]
  simp only [Srec]
  rw [if_neg hx, if_neg hnot, if_neg hpart, if_neg hne]
  exact le_of_eq (Finset.sum_congr rfl fun g _ => kidFac_Sfix roots a b P x g)

theorem Sfix_gen0 (ht : t < N) (x : Site) (hx : x ∉ roots t)
    (hpart : ¬ rootPartner (roots t) x) :
    (∏ c ∈ kids {x}, (1 + pp q r F t * Sfix q r F roots a b P N ∅ (t + 1) c)) - 1
      ≤ Sfix q r F roots a b P N ∅ t x := by
  have hnot : (t, x) ∉ (∅ : Finset Pin) := Finset.notMem_empty _
  rw [Sfix_eq_succ roots a b P ht]
  simp only [Srec]
  rw [if_neg hx, if_neg hnot, if_neg hpart, if_pos trivial]
  refine le_of_eq ?_
  congr 1

theorem Rcrec_zero (N t : ℕ) : 1 ≤ Rcrec q r F roots a b P N 0 t ∅ := by
  simp only [Rcrec]
  rw [if_pos trivial]

theorem Rcrec_step (N n t : ℕ) (B : Finset Pin) :
    ∑ B0 ∈ B.powerset,
      ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac q r F (Sfix q r F roots a b P N) t x g) *
          Rcrec q r F roots a b P N n (t + 1) (B \ B0)
      ≤ Rcrec q r F roots a b P N (n + 1) t B :=
  le_of_eq (by simp only [Rcrec])

end Conditions

/-! ### The labelled bound at the empty slice, and the assembly -/

theorem Labelling_empty_iff (t : ℕ) (P : Finset Pin) (hP : ∀ p ∈ P, t < p.1)
    (ℓ : Site → Finset Pin) (B : Finset Pin) :
    Labelling t P ∅ ℓ B ↔ (ℓ = fun _ => ∅) ∧ B = P := by
  constructor
  · rintro ⟨h1, -, h3, -, -, h6, -, -⟩
    refine ⟨funext fun x => h1 x (Finset.notMem_empty x), ?_⟩
    apply Finset.Subset.antisymm h3
    intro p hp
    rcases h6 p hp with ⟨x, hx, -⟩ | h
    · exact absurd hx (Finset.notMem_empty x)
    · exact h
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun _ _ => rfl, fun x hx => absurd hx (Finset.notMem_empty x), subset_rfl,
      fun x hx => absurd hx (Finset.notMem_empty x),
      fun x hx => absurd hx (Finset.notMem_empty x), fun p hp => Or.inr hp,
      fun x hx => absurd hx (Finset.notMem_empty x), hP⟩

/-- At the empty slice the labelled sum is the root charge of the whole pin set. -/
theorem labelled_rhs_empty (t : ℕ) (P : Finset Pin) (hP : ∀ p ∈ P, t < p.1)
    (S : Finset Pin → ℕ → Site → ℚ) (Rc : ℕ → ℕ → Finset Pin → ℚ) (n : ℕ) :
    (∑ ℓ ∈ Fintype.piFinset (fun _ : Site => P.powerset), ∑ B ∈ P.powerset,
      if Labelling t P ∅ ℓ B then (∏ x ∈ (∅ : Finset Site), S (ℓ x) t x) * Rc n t B else 0)
      = Rc n t P := by
  rw [Finset.sum_eq_single (fun _ => ∅)]
  · rw [Finset.sum_eq_single P]
    · rw [if_pos ((Labelling_empty_iff t P hP _ _).2 ⟨rfl, rfl⟩), Finset.prod_empty, one_mul]
    · intro B _ hB
      rw [if_neg]
      rw [Labelling_empty_iff t P hP]
      exact fun h => hB h.2
    · intro h
      exact absurd (Finset.mem_powerset.2 subset_rfl) h
  · intro ℓ _ hℓ
    refine Finset.sum_eq_zero fun B _ => ?_
    rw [if_neg]
    rw [Labelling_empty_iff t P hP]
    exact fun h => hℓ h.1
  · intro h
    exact absurd (Fintype.mem_piFinset.2 fun _ => Finset.mem_powerset.2 (Finset.empty_subset _)) h

/-- The pinned remainder: the sum over the nonempty paired pin families of the recursive root
charge of their pins.  (The gate `ordNodes (roots 0) ∅` is the empty set.) -/
def wo (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ Q ∈ ((Finset.univ : Finset (Fin (N + 1) → Finset Site)).erase (fun _ => ∅)).filter
      (fun Q => Q 0 = ordNodes (roots 0) ∅ ∧ PairedQ roots 0 Q),
    Rcrec q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q)

/-- The polymer-free assembly: the special product (Amine's `GCs_le`) plus the pinned remainder,
given the labelled bound for the recursive potentials at the empty slice. -/
theorem GC_le_Cg_add_wo {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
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
              (∏ x ∈ (∅ : Finset Site), Sfix q r F roots a b (pinsOf 0 Q) N (ℓ x) 0 x) *
                Rcrec q r F roots a b (pinsOf 0 Q) N N 0 B
            else 0) :
    GC q r F roots a b N 0 ∅ ≤ Cg Γ N 0 + wo q r F roots a b N := by
  rw [GC_eq_GCs_add_paired]
  refine add_le_add ?_ ?_
  · have h := GCs_le hr roots Sg Γ ha hb hroot1 hS0 hΓ1 hGam hHit hEv hGen N 0 ∅
    simpa using h
  · unfold wo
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

/-! ### The interface to the labelled product bound -/

/-- The labelled product bound with horizon `N`, as a statement: the node conditions are needed
only at dates below the horizon, and the bound is for the slices `t + n ≤ N`.  This is
`GCp_le_labelled` of `OrdLab` with the horizon guards `t < N`, `t + n ≤ N` added. -/
def LabelledBound (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ (P : Finset Pin) (S : Finset Pin → ℕ → Site → ℚ) (Rc : ℕ → ℕ → Finset Pin → ℚ),
    (∀ A t x, 0 ≤ S A t x) → (∀ n t B, 0 ≤ Rc n t B) →
    (∀ t x, x ∈ roots t → 1 + a t ≤ S ∅ t x) →
    (∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∈ P → (t, x) ∉ A →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
          kidFac q r F S t x g
        ≤ S (insert (t, x) A) t x) →
    (∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → rootPartner (roots t) x →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F S t x g ≤ S A t x) →
    (∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      A ≠ ∅ → (∀ p ∈ A, t < p.1) →
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F S t x g ≤ S A t x) →
    (∀ t x, t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c)) - 1 ≤ S ∅ t x) →
    (∀ t, 1 ≤ Rc 0 t ∅) →
    (∀ n t (B : Finset Pin), (∀ p ∈ B, t < p.1) →
      ∑ B0 ∈ B.powerset, ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter
          (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac q r F S t x g) * Rc n (t + 1) (B \ B0) ≤ Rc (n + 1) t B) →
    ∀ (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site), t + n ≤ N →
      pinsOf t Q = P →
      GCp q r F roots a b n t T Q ≤
        ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => P.powerset), ∑ B ∈ P.powerset,
          if Labelling t P T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0

/-- The assembly from the labelled product bound: `GC N 0 ∅ ≤ Cg Γ N 0 + wo`. -/
theorem GC_le_Cg_add_wo_of_labelled {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    (roots : ℕ → Finset Site) {a b : ℕ → ℚ} (Sg : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ Sg t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)
    (N : ℕ) (hL : LabelledBound q r F roots a b N) :
    GC q r F roots a b N 0 ∅ ≤ Cg Γ N 0 + wo q r F roots a b N :=
  GC_le_Cg_add_wo hr roots Sg Γ ha hb hroot1 hS0 hΓ1 hGam hHit hEv hGen N fun Q =>
    hL (pinsOf 0 Q) (Sfix q r F roots a b (pinsOf 0 Q) N) (Rcrec q r F roots a b (pinsOf 0 Q) N)
      (Sfix_nonneg hr roots ha hb _ N) (Rcrec_nonneg hr roots ha hb _ N)
      (fun t x hx => Sfix_hit roots a b _ N t x hx)
      (fun t x A ht hx _ hA _ => Sfix_forced roots a b _ ht x A hx hA)
      (fun t x A ht hx _ hp hA => Sfix_ev roots a b _ ht x A hx hp hA)
      (fun t x A ht hx _ hp hne hA => Sfix_genC roots a b _ ht x A hx hp hne hA)
      (fun t x ht hx _ hp => Sfix_gen0 roots a b _ ht x hx hp)
      (fun t => Rcrec_zero roots a b _ N t)
      (fun n t B _ => Rcrec_step roots a b _ N n t B)
      N 0 ∅ Q (by omega) rfl

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
