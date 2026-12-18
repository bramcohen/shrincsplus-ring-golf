import Uniform2754HighSourceOrderedEventBlock
/-!
The boundary between two blocks (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive.

* `prob_equiv`, `prob_coords_equiv` : probability is invariant under an `Equiv`; events on the two factors of an `Equiv Y ~ α × β` are independent.
* `prob_coord_pi` : one coordinate of a dependent product is independent of the others (`Equiv.piSplitAt`).
* `hw_of_coords` : `patIndep` for block `m` (aligned, `t0 = 4 m`): `Hi` may depend on the route and on every component of `Vector11` except component `m` (so on earlier blocks' Direct bits); the pattern of the block is a function of component `m` only (`ordinary v t = digitAt (v (t/4)) t`).
* `avg_fiber` : an average of `ind E * G (g b)` is the sum over the fibres of `g`.
* `box_step` : the box-class recursion step at one boundary.  `BV` (the block event) lies in `{A (out ∘ b)}`; for every outcome vector `f` in `A` the box `H_i ∧ out_i = f_i` satisfies the induction hypothesis `IH`
  (`P(history H'_f ∧ Rest) ≤ P(history H'_f) * Vn f`, the class closure being the hypothesis of the caller); then
  `P(history H ∧ BV ∧ Rest) ≤ avg(ind(history H b) * (if A (out ∘ b) then Vn (out ∘ b) else 0))`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

theorem prob_equiv {Y Z : Type} [Fintype Y] [Fintype Z] (e : Y ≃ Z) (R : Y → Prop) :
    probability R = probability (fun z => R (e.symm z)) := by
  classical
  unfold probability avg
  rw [Fintype.card_congr e]
  congr 1
  exact (Equiv.sum_comp e.symm (fun y => Masks.ind (R y))).symm

theorem prob_coords_equiv {Y α β : Type} [Fintype Y] [Fintype α] [Fintype β] (e : Y ≃ α × β) (y0 : Y)
    (P Q : Y → Prop) (hP : ∀ y y', (e y).1 = (e y').1 → (P y ↔ P y'))
    (hQ : ∀ y y', (e y).2 = (e y').2 → (Q y ↔ Q y')) :
    probability (fun y => P y ∧ Q y) = probability P * probability Q := by
  calc probability (fun y => P y ∧ Q y)
      = probability (fun z => P (e.symm z) ∧ Q (e.symm z)) := prob_equiv e _
    _ = probability (fun z => P (e.symm z)) * probability (fun z => Q (e.symm z)) :=
        prob_coords (e y0) _ _ (fun z z' h => hP _ _ (by simpa using h))
          (fun z z' h => hQ _ _ (by simpa using h))
    _ = probability P * probability Q := by
        rw [← prob_equiv e P, ← prob_equiv e Q]

/-- One coordinate of a dependent product is independent of the others. -/
theorem prob_coord_pi {Y R F ι : Type} [Fintype Y] [Fintype R] [Fintype F] [Fintype ι] [DecidableEq ι]
    {β : ι → Type} [∀ i, Fintype (β i)] (e : Y ≃ R × ((∀ i, β i) × F)) (m : ι) (y0 : Y)
    (P Q : Y → Prop)
    (hP : ∀ y y', (e y).1 = (e y').1 → (e y).2.2 = (e y').2.2 →
      (∀ j, j ≠ m → (e y).2.1 j = (e y').2.1 j) → (P y ↔ P y'))
    (hQ : ∀ y y', (e y).2.1 m = (e y').2.1 m → (Q y ↔ Q y')) :
    probability (fun y => P y ∧ Q y) = probability P * probability Q := by
  let e' : Y ≃ (R × ((∀ j : { j // j ≠ m }, β j) × F)) × β m :=
    (e.trans (Equiv.prodCongr (Equiv.refl R) (Equiv.prodCongr (Equiv.piSplitAt m β) (Equiv.refl F)))).trans
      ⟨fun p => ((p.1, p.2.1.2, p.2.2), p.2.1.1), fun q => (q.1.1, (q.2, q.1.2.1), q.1.2.2),
        fun _ => rfl, fun _ => rfl⟩
  have h1 : ∀ y, (e' y).2 = (e y).2.1 m := fun y => rfl
  have h2 : ∀ y, (e' y).1 = ((e y).1, (fun j : { j // j ≠ m } => (e y).2.1 j.1), (e y).2.2) :=
    fun y => rfl
  refine prob_coords_equiv e' y0 P Q ?_ ?_
  · intro y y' h
    rw [h2, h2] at h
    obtain ⟨ha, h'⟩ := Prod.mk.inj h
    obtain ⟨hb, hc⟩ := Prod.mk.inj h'
    refine hP y y' ha hc fun j hj => ?_
    exact congrFun hb ⟨j, hj⟩
  · intro y y' h
    rw [h1, h1] at h
    exact hQ y y' h

/-- **`patIndep` across blocks.**  `t0 = 4 m`: the pattern of the block is read from component `m` of `Vector11` only; an event `Hi` that depends on the route and on the other components is independent of it. -/
theorem hw_of_coords (x : Ticket) (t0 : ℕ) (m : Fin 11) (ht0 : t0 = 4 * m.val)
    (Hi : Ticket → Prop)
    (hHi : ∀ y y' : Ticket, y.1 = y'.1 → (Paths.splitRanks y.2).2 = (Paths.splitRanks y'.2).2 →
      (∀ j, j ≠ m → (Paths.splitRanks y.2).1 j = (Paths.splitRanks y'.2).1 j) → (Hi y ↔ Hi y'))
    (W : Ticket → Prop) (pat : Pat) (hW : ∀ y, W y ↔ Hi y ∧ patOf x t0 y = pat) :
    probability W = patLaw x t0 pat * probability Hi := by
  have y0 : Ticket := ((⟨0, by norm_num⟩, ⟨0, by norm_num⟩), ⟨0, by norm_num⟩)
  let e : Ticket ≃ _root_.Alias29.Digest.Route × (Paths.Vector11 × Fin 255) := Equiv.prodCongr (Equiv.refl _) Paths.splitRanks
  have hpat : ∀ y y' : Ticket, (Paths.splitRanks y.2).1 m = (Paths.splitRanks y'.2).1 m →
      patOf x t0 y = patOf x t0 y' := by
    intro y y' h
    funext d
    have hd : (t0 + d.val) / 4 = m.val := by have := d.isLt; omega
    have e1 : Event.digits y (t0 + d.val) = Paths.digitAt _ ((Paths.splitRanks y.2).1 m) (t0 + d.val) :=
      Paths.ordinaryAt _ _ m hd
    have e2 : Event.digits y' (t0 + d.val) = Paths.digitAt _ ((Paths.splitRanks y'.2).1 m) (t0 + d.val) :=
      Paths.ordinaryAt _ _ m hd
    simp only [patOf, e1, e2, h]
  have h := prob_coord_pi e m y0 Hi (fun y => patOf x t0 y = pat)
    (fun y y' h1 h2 h3 => hHi y y' h1 h2 h3)
    (fun y y' h => by rw [hpat y y' h])
  rw [prob_congr hW, h, mul_comm]
  rfl

theorem avg_fiber {A K : Type} [Fintype A] [Fintype K] (E : A → Prop) (g : A → K) (G : K → ℚ) :
    avg (fun b => Masks.ind (E b) * G (g b)) = ∑ f, G f * probability (fun b => E b ∧ g b = f) := by
  classical
  have e : ∀ b, Masks.ind (E b) * G (g b) = ∑ f, G f * Masks.ind (E b ∧ g b = f) := by
    intro b
    by_cases hE : E b
    · rw [Finset.sum_eq_single (g b)]
      · simp [Masks.ind, hE]
      · intro f _ hne
        have : ¬ (E b ∧ g b = f) := fun h => hne h.2.symm
        simp [Masks.ind, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [Masks.ind, hE]
  unfold probability avg
  simp_rw [e]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- **The box-class recursion step at one boundary.** -/
theorem box_step {q : ℕ} (H : Fin q → Ticket → Prop) (BV Rest : Bucket q → Prop) (out : Ticket → RE)
    (A : (Fin q → RE) → Prop) [DecidablePred A] (Vn : (Fin q → RE) → ℚ) (hV0 : ∀ f, 0 ≤ Vn f)
    (hA : ∀ b, history H b → BV b → A (fun i => out (b i)))
    (IH : ∀ f, A f →
      probability (fun b => history (fun i y => H i y ∧ out y = f i) b ∧ Rest b) ≤
        probability (history (fun i y => H i y ∧ out y = f i)) * Vn f) :
    probability (fun b => history H b ∧ BV b ∧ Rest b) ≤
      avg (fun b : Bucket q => Masks.ind (history H b) *
        (if A (fun i => out (b i)) then Vn (fun i => out (b i)) else 0)) := by
  classical
  have hhist : ∀ f b, history (fun i y => H i y ∧ out y = f i) b ↔
      history H b ∧ (fun i => out (b i)) = f := by
    intro f b
    unfold history
    constructor
    · intro h
      exact ⟨fun i => (h i).1, funext fun i => (h i).2⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, congrFun h2 i⟩
  have h1 : probability (fun b => history H b ∧ BV b ∧ Rest b) ≤
      probability (fun b => (history H b ∧ A (fun i => out (b i))) ∧ Rest b) :=
    probMono fun b hb => ⟨⟨hb.1, hA b hb.1 hb.2.1⟩, hb.2.2⟩
  have h2 : probability (fun b => (history H b ∧ A (fun i => out (b i))) ∧ Rest b) =
      ∑ f : Fin q → RE, (if A f then probability (fun b => history (fun i y => H i y ∧ out y = f i) b ∧ Rest b)
        else 0) := by
    have hp := prob_partition (fun b => (history H b ∧ A (fun i => out (b i))) ∧ Rest b)
      (fun b => fun i => out (b i)) (fun _ => True)
    have hl : probability (fun b => (history H b ∧ A (fun i => out (b i))) ∧ Rest b) =
        probability (fun b => ((history H b ∧ A (fun i => out (b i))) ∧ Rest b) ∧ True) :=
      prob_congr fun b => by tauto
    rw [hl, ← hp]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [if_pos trivial]
    by_cases hf : A f
    · rw [if_pos hf]
      exact prob_congr fun b => by
        rw [hhist f b]
        constructor
        · rintro ⟨⟨⟨hh, _⟩, hr⟩, ho⟩
          exact ⟨⟨hh, ho⟩, hr⟩
        · rintro ⟨⟨hh, ho⟩, hr⟩
          exact ⟨⟨⟨hh, by rw [ho]; exact hf⟩, hr⟩, ho⟩
    · rw [if_neg hf]
      exact prob_zero _ fun b hb => hf (hb.2 ▸ hb.1.1.2)
  have h3 : avg (fun b : Bucket q => Masks.ind (history H b) *
        (if A (fun i => out (b i)) then Vn (fun i => out (b i)) else 0)) =
      ∑ f : Fin q → RE, (if A f then Vn f else 0) *
        probability (fun b => history H b ∧ (fun i => out (b i)) = f) :=
    avg_fiber (history H) (fun b => fun i => out (b i)) (fun f => if A f then Vn f else 0)
  rw [h3]
  refine h1.trans (h2.le.trans ?_)
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases hf : A f
  · rw [if_pos hf, if_pos hf]
    refine (IH f hf).trans ?_
    rw [mul_comm, prob_congr (hhist f)]
  · rw [if_neg hf, if_neg hf, zero_mul]

#print axioms hw_of_coords
#print axioms box_step
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
