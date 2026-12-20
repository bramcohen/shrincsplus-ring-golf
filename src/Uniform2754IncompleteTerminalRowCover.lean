import Uniform2754IncompleteTerminalRepairCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {X Y : Type}

theorem chargeCover (A : Finset X) (T : Finset Y) (f : X → ℚ) (g : Y → ℚ)
    (P : X → Y → Prop) (nn : ∀ x ∈ A, 0 ≤ f x)
    (cover : ∀ x ∈ A, ∃ y ∈ T, P x y)
    (bound : ∀ y ∈ T, ∀ D ⊆ A, (∀ x ∈ D, P x y) → ∑ x ∈ D, f x ≤ g y) :
    ∑ x ∈ A, f x ≤ ∑ y ∈ T, g y := by
  refine le_trans (b := ∑ y ∈ T, ∑ x ∈ A, if P x y then f x else 0) ?_ ?_
  · rw [sum_comm]
    apply sum_le_sum
    intro x hx
    obtain ⟨y,hy,h⟩ := cover x hx
    refine le_trans ?_ (single_le_sum (fun _ _ => ite_nonneg (nn x hx) le_rfl) hy)
    simp [h]
  apply sum_le_sum
  intro y hy
  rw [←sum_filter]
  exact bound y hy _ (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)

def rowFee (p : ℕ → ℚ≥0 × ℚ≥0) (s u : Finset (Fin n)) (e : Shape n) :=
  ∏ i ∈ s, unitFee p (decide (i ∈ u)) (e.2 i)

theorem rowFeeNN (p : ℕ → ℚ≥0 × ℚ≥0) (s u : Finset (Fin n)) (e : Shape n) :
    0 ≤ rowFee p s u e := by
  apply prod_nonneg
  intro i _
  unfold unitFee
  split <;> positivity

def rowChoices (s u : Finset (Fin n)) :=
  (range (s.card+1)).sigma fun m =>
    (range ((s ∩ u).card+1)).sigma fun d => splits s u m d

theorem rowChoice {s u v : Finset (Fin n)} (sub : v ⊆ s) :
    (⟨v.card,⟨(v ∩ u).card,v⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, Finset (Fin n)) ∈ rowChoices s u := by
  have l := card_le_card (inter_subset_inter sub (Subset.refl u))
  exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card sub)),
    mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,rfl⟩,rfl⟩⟩⟩

#print axioms chargeCover

theorem rowBound (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (w : ℕ)
    (u : Finset (Fin n)) (E : X → Shape n) (I : List ℕ) (s : Finset (Fin n))
    (A : Finset X)
    (inj : ∀ x ∈ A, ∀ y ∈ A, (∀ i ∈ s, (E x).2 i = (E y).2 i) → x = y)
    (cov : ∀ x ∈ A, coveredRows B bs w u (E x) I s) :
    ∑ x ∈ A, rowFee p s u (E x) ≤ namedRows p B bs w u I s := by
  induction I generalizing A s with
  | nil =>
    rw [namedRows]
    rcases A.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp only [sum_empty]
      split <;> norm_num
    have e := cov x hx
    rw [coveredRows] at e
    subst s
    have one : A = {x} := eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun y hy => inj y hy x hx (by simp)⟩
    simp [one,rowFee]
  | cons i I ih =>
    let rest := fun v => namedRows p B bs w u I (s \ v)
    let P := fun (x : X) (v : Finset (Fin n)) =>
      (1 ≤ v.card ∧ v.card ≤ 28) ∧
      (∃ z ∈ layouts B bs (w+i) v.card v u, Layout.fits z (E x)) ∧
      coveredRows B bs w u (E x) I (s \ v)
    have eq : namedRows p B bs w u (i::I) s =
        ∑ c ∈ rowChoices s u, namedSlot p B bs (w+i) c.2.2 u * rest c.2.2 := by
      simp only [namedRows,rowChoices,sum_sigma,rest]
    rw [eq]
    apply chargeCover _ _ _ _ (fun x c => P x c.2.2) (fun _ _ => rowFeeNN ..)
    · intro x hx
      have a := cov x hx
      rw [coveredRows] at a
      obtain ⟨v,hv,l,h,z,r⟩ := a
      exact ⟨_,rowChoice hv,⟨l,h⟩,z,r⟩
    rintro ⟨m,d,v⟩ hc D sub hd
    have vs : v ⊆ s := (splitSizes (mem_sigma.mp (mem_sigma.mp hc).2).2).1
    change ∑ x ∈ D, rowFee p s u (E x) ≤ namedSlot p B bs (w+i) v u * rest v
    rw [namedSlot]
    split
    · rw [sum_mul]
      apply chargeCover _ _ _ _ (fun x z => Layout.fits z (E x)) (fun _ _ => rowFeeNN ..)
      · exact fun x hx => (hd x hx).2.1
      intro z _ F fd fit
      have unique : ∀ x ∈ F, ∀ y ∈ F, (∀ j ∈ s \ v, (E x).2 j = (E y).2 j) → x = y := by
        intro x hx y hy agree
        apply inj x (sub (fd hx)) y (sub (fd hy))
        intro j hj
        by_cases a : j ∈ v
        · exact Layout.recover (fit x hx) (fit y hy) j a
        exact agree j (mem_sdiff.mpr ⟨hj,a⟩)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (ih _ F unique (fun x hx => (hd x (fd hx)).2.2)) (layoutNN p z))
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      rw [Layout.billEq p (fit x hx),mul_comm]
      unfold rowFee
      rw [prod_sdiff vs]
    · rename_i bad
      have empty : D = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => bad (hd x hx).1
      simp [empty]

#print axioms rowBound
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
