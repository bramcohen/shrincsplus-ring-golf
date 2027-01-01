import Uniform2754TransportBottomDriverProbe

/-! # Middle probes by pairwise transport of winning mass (`9.5`, `9.5.2.2`, `1.1.1.13.7.20`)

Formalizes `docs/reduction/ProbeMass2752.md` in `Uniform2754.Menu.Transport.Probe`:
* `mass_average`: local box inequality for winning mass under pairwise adjacent transport.
* `move_of_transport`: sufficient local comparison from a nonnegative rational transport matrix `F`
  on a finite lift space `Y`.
* `move_of_coupling`: coupled random seed specialization of `move_of_transport`.
* `middle_probe_of_box_law` and `middle_probe_steps_of_box_law`: finite context and step assembly
  producing the `ceiling` (`readerGamma`) bound with zero additional security cost.
-/

namespace Uniform2754.Menu.Transport.Probe
open Finset Fintype
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 550

private theorem box_update {D : Type} [Fintype D] [DecidableEq D]
    (E : D → Finset Label) {x : D → Label} {j : D} {u : Label}
    (hx : x ∈ box E) (hu : u ∈ allowed E j) :
    Function.update x j u ∈ box E := by
  apply mem_piFinset.mpr
  intro i
  by_cases e : i = j
  · subst e
    rw [Function.update_self]
    exact hu
  · rw [Function.update_of_ne e]
    exact mem_piFinset.mp hx i

/-- Local box inequality for winning mass under adjacent-coordinate transport (`ProbeMass2752.md`). -/
theorem mass_average {D : Type} [Fintype D] [DecidableEq D]
    (E : D → Finset Label) (small : ∀ j, (E j).card ≤ 24)
    (p : (D → Label) → D → Label → ℚ)
    (pos : ∀ x ∈ box E, ∀ j a, 0 ≤ p x j a)
    (move : ∀ x ∈ box E, ∀ j u, u ∈ allowed E j →
      p x j (x j) ≤ p (Function.update x j u) j (x j)) :
    (∑ x ∈ box E, weight E x * ∑ j, p x j (x j)) ≤
      (∑ y ∈ box E, weight E y * ∑ j, ∑ a, p y j a) * ceiling := by
  have hc : 0 ≤ ceiling := div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  simp_rw [mul_sum]
  rw [sum_mul]
  simp_rw [sum_mul]
  rw [sum_comm]
  rw [sum_comm (s := box E)]
  refine sum_le_sum fun j _ => ?_
  have hL : (∑ x ∈ box E, weight E x * p x j (x j)) =
      ∑ x ∈ box E, ∑ u ∈ allowed E j, weight E x * atom E j u * p x j (x j) := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, ← mul_sum, sum_atom E small j, mul_one]
  rw [hL]
  have hstep : (∑ x ∈ box E, ∑ u ∈ allowed E j, weight E x * atom E j u * p x j (x j)) ≤
      ∑ x ∈ box E, ∑ u ∈ allowed E j,
        weight E (Function.update x j u) * p (Function.update x j u) j (x j) * ceiling := by
    refine sum_le_sum fun x hx => sum_le_sum fun u hu => ?_
    rw [transfer E x j u]
    have h1 : atom E j (x j) * p x j (x j) ≤ ceiling * p (Function.update x j u) j (x j) :=
      mul_le_mul (limits E small j (x j)).2 (move x hx j u hu) (pos x hx j (x j)) hc
    have h2 := mul_le_mul_of_nonneg_left h1 (positive E small (Function.update x j u))
    calc
      weight E (Function.update x j u) * atom E j (x j) * p x j (x j)
        = weight E (Function.update x j u) * (atom E j (x j) * p x j (x j)) := mul_assoc _ _ _
      _ ≤ weight E (Function.update x j u) * (ceiling * p (Function.update x j u) j (x j)) := h2
      _ = weight E (Function.update x j u) * p (Function.update x j u) j (x j) * ceiling := by
        rw [mul_comm ceiling, ← mul_assoc]
  refine hstep.trans ?_
  have hbij : (∑ x ∈ box E, ∑ u ∈ allowed E j,
        weight E (Function.update x j u) * p (Function.update x j u) j (x j) * ceiling) =
      ∑ y ∈ box E, ∑ a ∈ allowed E j, weight E y * p y j a * ceiling := by
    rw [← sum_product', ← sum_product']
    refine Finset.sum_bij (fun q _ => (Function.update q.1 j q.2, q.1 j)) ?_ ?_ ?_ ?_
    · intro q hq
      rcases mem_product.mp hq with ⟨hx, hu⟩
      exact mem_product.mpr ⟨box_update E hx hu, mem_piFinset.mp hx j⟩
    · intro q1 _ q2 _ heq
      have h1 : Function.update q1.1 j q1.2 = Function.update q2.1 j q2.2 :=
        congrArg Prod.fst heq
      have h2 : q1.1 j = q2.1 j := congrArg Prod.snd heq
      have hx : q1.1 = q2.1 := by
        funext i
        by_cases e : i = j
        · subst e; exact h2
        · have hi := congrFun h1 i
          rwa [Function.update_of_ne e, Function.update_of_ne e] at hi
      have hu : q1.2 = q2.2 := by
        have hj := congrFun h1 j
        rwa [Function.update_self, Function.update_self] at hj
      exact Prod.ext hx hu
    · intro y hy
      rcases mem_product.mp hy with ⟨hyb, hya⟩
      refine ⟨(Function.update y.1 j y.2, y.1 j), ?_, ?_⟩
      · exact mem_product.mpr ⟨box_update E hyb hya, mem_piFinset.mp hyb j⟩
      · refine Prod.ext ?_ (Function.update_self j y.2 y.1)
        funext i
        by_cases e : i = j
        · subst e; rw [Function.update_self]
        · rw [Function.update_of_ne e, Function.update_of_ne e]
    · intro _ _; rfl
  rw [hbij]
  refine sum_le_sum fun y hy => ?_
  rw [← sum_mul, ← mul_sum]
  have hsub : (∑ a ∈ allowed E j, p y j a) ≤ ∑ a : Label, p y j a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => pos y hy j a)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsub (positive E small y)) hc

/-- Projected probe mass at coordinate `j` and guess `a` on lift space `Y`. -/
def projMass {D Y : Type} [Fintype Y] [DecidableEq D]
    (K : (D → Label) → Y → ℚ) (r : (D → Label) → Y → Option (D × Label))
    (x : D → Label) (j : D) (a : Label) : ℚ :=
  ∑ l ∈ univ.filter (fun l => r x l = some (j, a)), K x l

/-- Sufficient local comparison from a nonnegative rational transport matrix `F` on `Y × Y`
(`ProbeMass2752.md` §2). -/
theorem move_of_transport {D Y : Type} [Fintype Y] [DecidableEq D]
    (K : (D → Label) → Y → ℚ) (r : (D → Label) → Y → Option (D × Label))
    (x y : D → Label) (j : D) (F : Y → Y → ℚ)
    (hF_nn : ∀ l t, 0 ≤ F l t)
    (hrow : ∀ l, r x l = some (j, x j) → (∑ t, F l t) = K x l)
    (hcol : ∀ t, (∑ l, F l t) ≤ K y t)
    (hsupp : ∀ l t, r x l = some (j, x j) → 0 < F l t → r y t = some (j, x j)) :
    projMass K r x j (x j) ≤ projMass K r y j (x j) := by
  unfold projMass
  set W := univ.filter (fun l : Y => r x l = some (j, x j))
  set T := univ.filter (fun t : Y => r y t = some (j, x j))
  have hL : (∑ l ∈ W, K x l) = ∑ t : Y, ∑ l ∈ W, F l t := by
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    exact (hrow l (mem_filter.mp hl).2).symm
  rw [hL]
  have hzero : ∀ t ∈ univ, t ∉ T → (∑ l ∈ W, F l t) = 0 := by
    intro t _ ht
    refine sum_eq_zero fun l hl => ?_
    have hnn := hF_nn l t
    by_contra hne
    have hpos : 0 < F l t := lt_of_le_of_ne hnn (Ne.symm hne)
    exact ht (mem_filter.mpr ⟨mem_univ t, hsupp l t (mem_filter.mp hl).2 hpos⟩)
  rw [← sum_subset (subset_univ T) hzero]
  refine sum_le_sum fun t _ => ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun l _ _ => hF_nn l t)).trans (hcol t)

/-- Coupled random seed specialization of `move_of_transport` (`ProbeMass2752.md` §2). -/
theorem move_of_coupling {D Y S : Type} [Fintype Y] [Fintype S] [DecidableEq D]
    (K : (D → Label) → Y → ℚ) (r : (D → Label) → Y → Option (D × Label))
    (x y : D → Label) (j : D)
    (w : S → ℚ) (f g : S → Y)
    (hw : ∀ s, 0 ≤ w s)
    (hf : ∀ l, r x l = some (j, x j) → (∑ s ∈ univ.filter (fun s => f s = l), w s) = K x l)
    (hg : ∀ t, (∑ s ∈ univ.filter (fun s => g s = t), w s) ≤ K y t)
    (hs : ∀ s, r x (f s) = some (j, x j) → 0 < w s → r y (g s) = some (j, x j)) :
    projMass K r x j (x j) ≤ projMass K r y j (x j) := by
  let F : Y → Y → ℚ := fun l t => ∑ s ∈ univ.filter (fun s => f s = l ∧ g s = t), w s
  refine move_of_transport K r x y j F ?_ ?_ ?_ ?_
  · intro l t
    exact sum_nonneg fun s _ => hw s
  · intro l hl
    have hpart : (∑ t : Y, F l t) = ∑ s ∈ univ.filter (fun s => f s = l), w s := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun s => f s = l))
        (t := (univ : Finset Y)) (g := g) (f := w) (fun _ _ => mem_univ _)
      rw [← hfib]
      refine sum_congr rfl fun t _ => ?_
      refine sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [mem_filter, mem_univ, true_and]
    rw [hpart]
    exact hf l hl
  · intro t
    have hpart : (∑ l : Y, F l t) = ∑ s ∈ univ.filter (fun s => g s = t), w s := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun s => g s = t))
        (t := (univ : Finset Y)) (g := f) (f := w) (fun _ _ => mem_univ _)
      rw [← hfib]
      refine sum_congr rfl fun l _ => ?_
      refine sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [mem_filter, mem_univ, true_and, and_comm]
    rw [hpart]
    exact hg t
  · intro l t hl hpos
    by_contra hne
    have hz : F l t = 0 := by
      refine sum_eq_zero fun s hsm => ?_
      rcases (mem_filter.mp hsm).2 with ⟨hfl, hgt⟩
      have hnn := hw s
      by_contra hwn
      have hwp : 0 < w s := lt_of_le_of_ne hnn (Ne.symm hwn)
      have hrx : r x (f s) = some (j, x j) := hfl.symm ▸ hl
      have hry := hs s hrx hwp
      rw [hgt] at hry
      exact hne hry
    exact lt_irrefl 0 (hz ▸ hpos)

/-- Single-step context assembly of `mass_average` on projected lift masses (`ProbeMass2752.md` §3). -/
theorem middle_probe_of_box_law {C : Type} [Fintype C]
    (D : C → Type) [∀ c, Fintype (D c)] [∀ c, DecidableEq (D c)]
    (Y : C → Type) [∀ c, Fintype (Y c)]
    (E : ∀ c, D c → Finset Label) (small : ∀ c j, (E c j).card ≤ 24)
    (a : C → ℚ) (ha : ∀ c, 0 ≤ a c)
    (K : ∀ c, (D c → Label) → Y c → ℚ)
    (hK : ∀ c, ∀ x ∈ box (E c), ∀ l, 0 ≤ K c x l)
    (r : ∀ c, (D c → Label) → Y c → Option (D c × Label))
    (move : ∀ c, ∀ x ∈ box (E c), ∀ j u, u ∈ allowed (E c) j →
      projMass (K c) (r c) x j (x j) ≤ projMass (K c) (r c) (Function.update x j u) j (x j)) :
    (∑ c : C, a c * ∑ x ∈ box (E c), weight (E c) x *
        ∑ l : Y c, if (∃ j, r c x l = some (j, x j)) then K c x l else 0) ≤
      (∑ c : C, a c * ∑ y ∈ box (E c), weight (E c) y *
        ∑ l : Y c, if (r c y l).isSome then K c y l else 0) * ceiling := by
  rw [sum_mul]
  refine sum_le_sum fun c _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ha c)
  have hpos : ∀ x ∈ box (E c), ∀ j v, 0 ≤ projMass (K c) (r c) x j v := by
    intro x hx j v
    exact sum_nonneg fun l _ => hK c x hx l
  have havg := mass_average (E c) (small c) (projMass (K c) (r c)) hpos (move c)
  have hL : (∑ x ∈ box (E c), weight (E c) x *
        ∑ l : Y c, if (∃ j, r c x l = some (j, x j)) then K c x l else 0) =
      ∑ x ∈ box (E c), weight (E c) x * ∑ j, projMass (K c) (r c) x j (x j) := by
    refine sum_congr rfl fun x _ => congrArg (weight (E c) x * ·) ?_
    unfold projMass
    simp_rw [← sum_filter]
    rw [← sum_biUnion]
    · refine sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    · intro j1 _ j2 _ hne
      rw [Finset.disjoint_left]
      intro l h1 h2
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      rw [e1] at e2
      exact hne (congrArg Prod.fst (Option.some.inj e2))
  have hR : (∑ y ∈ box (E c), weight (E c) y *
        ∑ l : Y c, if (r c y l).isSome then K c y l else 0) =
      ∑ y ∈ box (E c), weight (E c) y * ∑ j, ∑ v, projMass (K c) (r c) y j v := by
    refine sum_congr rfl fun y _ => congrArg (weight (E c) y * ·) ?_
    unfold projMass
    simp_rw [← sum_filter]
    have hinner : ∀ j : D c,
        (∑ v : Label, ∑ l ∈ univ.filter (fun l => r c y l = some (j, v)), K c y l) =
          ∑ l ∈ univ.filter (fun l => ∃ v, r c y l = some (j, v)), K c y l := by
      intro j
      rw [← sum_biUnion]
      · refine sum_congr ?_ fun _ _ => rfl
        ext l
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      · intro v1 _ v2 _ hne
        rw [Finset.disjoint_left]
        intro l h1 h2
        have e1 := (mem_filter.mp h1).2
        have e2 := (mem_filter.mp h2).2
        rw [e1] at e2
        exact hne (congrArg Prod.snd (Option.some.inj e2))
    simp_rw [hinner]
    rw [← sum_biUnion]
    · refine sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro h
        cases hrc : r c y l with
        | none => simp [hrc] at h
        | some p => exact ⟨p.1, p.2, hrc⟩
      · rintro ⟨j, v, hrc⟩
        simp [hrc]
    · intro j1 _ j2 _ hne
      rw [Finset.disjoint_left]
      intro l h1 h2
      rcases (mem_filter.mp h1).2 with ⟨v1, e1⟩
      rcases (mem_filter.mp h2).2 with ⟨v2, e2⟩
      rw [e1] at e2
      exact hne (congrArg Prod.fst (Option.some.inj e2))
  rw [hL, hR]
  exact havg

/-- Multi-step assembly over finite steps `t : Fin N` (`ProbeMass2752.md` §3). -/
theorem middle_probe_steps_of_box_law {N : ℕ}
    (C : Fin N → Type) [∀ t, Fintype (C t)]
    (D : ∀ t, C t → Type) [∀ t c, Fintype (D t c)] [∀ t c, DecidableEq (D t c)]
    (Y : ∀ t, C t → Type) [∀ t c, Fintype (Y t c)]
    (E : ∀ t c, D t c → Finset Label) (small : ∀ t c j, (E t c j).card ≤ 24)
    (a : ∀ t, C t → ℚ) (ha : ∀ t c, 0 ≤ a t c)
    (K : ∀ t c, (D t c → Label) → Y t c → ℚ)
    (hK : ∀ t c, ∀ x ∈ box (E t c), ∀ l, 0 ≤ K t c x l)
    (r : ∀ t c, (D t c → Label) → Y t c → Option (D t c × Label))
    (move : ∀ t c, ∀ x ∈ box (E t c), ∀ j u, u ∈ allowed (E t c) j →
      projMass (K t c) (r t c) x j (x j) ≤
        projMass (K t c) (r t c) (Function.update x j u) j (x j)) :
    (∑ t : Fin N, ∑ c : C t, a t c * ∑ x ∈ box (E t c), weight (E t c) x *
        ∑ l : Y t c, if (∃ j, r t c x l = some (j, x j)) then K t c x l else 0) ≤
      (∑ t : Fin N, ∑ c : C t, a t c * ∑ y ∈ box (E t c), weight (E t c) y *
        ∑ l : Y t c, if (r t c y l).isSome then K t c y l else 0) * ceiling := by
  rw [sum_mul]
  exact sum_le_sum fun t _ =>
    middle_probe_of_box_law (D t) (Y t) (E t) (small t) (a t) (ha t) (K t) (hK t) (r t) (move t)

#print axioms mass_average
#print axioms move_of_transport
#print axioms move_of_coupling
#print axioms middle_probe_of_box_law
#print axioms middle_probe_steps_of_box_law
end
end Uniform2754.Menu.Transport.Probe
