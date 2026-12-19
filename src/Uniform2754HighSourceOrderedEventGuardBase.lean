import Uniform2754HighSourceOrderedEventCoverValue
import Uniform2754HighSourceOrderedEventBoundaryLink
/-!
The tail base case (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `atomSet k x y` : the Guard atoms the helper `y` supplies against the target `x`: `0 = GuardS`, `1 = GuardT`, `2 = GuardR` of `Event.terminal`.
* `covered_guard` : if every atom is supplied by some helper then `Guard` holds (the `R` branch).
* `guard_cover_le` : `states_dom` for the atom sets: `P(history H and Covered) <= (prod P(H i)) * stSum nu covInd` under the slot hypothesis `hle` (the leaf).
* `guardVal`, `stSum_classes` : with companions `C` (law `nuC`) and background (law `nuB`) the value is `sum_J (-1)^|J| aC(J)^c aB(J)^(q - c)`, the model's `guard_vector[c]`.
* `guard_base` : `P(history H and Guard) <= P(history H) * (guardVal + W)`, `W` the XBranch hypothesis: `P(history H and Guard and not Covered) <= P(history H) * W`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- The Guard atoms a helper supplies: `0` = `GuardS`, `1` = `GuardT`, `2` = `GuardR`, of the terminal ends. -/
def atomSet (k : Fin 3) (x y : Ticket) : Finset (Fin 3) :=
  Finset.univ.filter fun a =>
    if a.val = 0 then GuardS (Event.terminal k y) (Event.terminal k x)
    else if a.val = 1 then GuardT (Event.terminal k y) (Event.terminal k x)
    else GuardR (Event.terminal k y) (Event.terminal k x)

theorem covered_guard (k : Fin 3) (x : Ticket) {q : ℕ} (b : Bucket q)
    (h : Covered (fun i => atomSet k x (b i))) : Guard (Event.terminal k ∘ b) (Event.terminal k x) := by
  obtain ⟨iS, hS⟩ := h 0
  obtain ⟨iT, hT⟩ := h 1
  obtain ⟨iR, hR⟩ := h 2
  simp only [atomSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT hR
  refine ⟨⟨iS, ?_⟩, ⟨iT, ?_⟩, Or.inl ⟨iR, ?_⟩⟩
  · simpa using hS
  · simpa using hT
  · simpa using hR

theorem guard_cover_le (k : Fin 3) (x : Ticket) {q : ℕ} (H : Fin q → Ticket → Prop)
    (ν : Fin q → Finset (Fin 3) → ℚ) (hPos : ∀ i, 0 < probability (H i))
    (hν0 : ∀ i s, 0 ≤ ν i s) (hν1 : ∀ i, ∑ s, ν i s = 1)
    (hle : ∀ i s, s ≠ ∅ → probability (fun y => H i y ∧ atomSet k x y = s) ≤ probability (H i) * ν i s) :
    probability (fun b => history H b ∧ Covered (fun i => atomSet k x (b i))) ≤
      (∏ i, probability (H i)) * stSum ν covInd := by
  have h := states_dom H (atomSet k x) covInd ∅ ν hPos hν0 hν1 hle covInd_bottom
  have e : avg (fun b : Bucket q => Masks.ind (history H b) * covInd (fun i => atomSet k x (b i))) =
      probability (fun b => history H b ∧ Covered (fun i => atomSet k x (b i))) := by
    unfold probability
    congr 1
    funext b
    unfold Masks.ind covInd
    by_cases h1 : history H b <;> by_cases h2 : Covered (fun i => atomSet k x (b i)) <;> simp [h1, h2]
  rw [← e]
  exact h

/-- The model value: companions `c` with law `nuC`, background `q - c` with law `nuB`. -/
def guardVal {A : Type} [Fintype A] [DecidableEq A] (νC νB : Finset A → ℚ) (q c : ℕ) : ℚ :=
  ∑ J : Finset A, (-1 : ℚ) ^ J.card *
    ((∑ s : Finset A, if Disjoint s J then νC s else 0) ^ c *
      (∑ s : Finset A, if Disjoint s J then νB s else 0) ^ (q - c))

theorem stSum_classes {A : Type} [Fintype A] [DecidableEq A] {q : ℕ} (C : Finset (Fin q))
    (νC νB : Finset A → ℚ) :
    stSum (fun i : Fin q => if i ∈ C then νC else νB) covInd = guardVal νC νB q C.card := by
  rw [stSum_cover]
  unfold guardVal
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  have hc : (Finset.univ.filter fun i : Fin q => i ∈ C).card = C.card := by
    congr 1; ext i; simp
  have hn : (Finset.univ.filter fun i : Fin q => ¬ i ∈ C).card = q - C.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
      (p := fun i : Fin q => i ∈ C)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have e : ∀ i : Fin q, (∑ s : Finset A, if Disjoint s J then (if i ∈ C then νC else νB) s else 0) =
      if i ∈ C then (∑ s : Finset A, if Disjoint s J then νC s else 0)
        else (∑ s : Finset A, if Disjoint s J then νB s else 0) := by
    intro i
    by_cases h : i ∈ C <;> simp [h]
  simp only [e]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hc, hn]

/-- **The tail base case.**  `C` = the companion slots (law `nuC`, exact), all other slots background (law `nuB`, the five-state law); `hleC`, `hleB` are the slot leaves;
`hX` the XBranch hypothesis. -/
theorem guard_base (k : Fin 3) (x : Ticket) {q : ℕ} (H : Fin q → Ticket → Prop)
    (C : Finset (Fin q)) (νC νB : Finset (Fin 3) → ℚ)
    (hPos : ∀ i, 0 < probability (H i))
    (hC0 : ∀ s, 0 ≤ νC s) (hC1 : ∑ s, νC s = 1) (hB0 : ∀ s, 0 ≤ νB s) (hB1 : ∑ s, νB s = 1)
    (hleC : ∀ i ∈ C, ∀ s, s ≠ ∅ → probability (fun y => H i y ∧ atomSet k x y = s) ≤ probability (H i) * νC s)
    (hleB : ∀ i, i ∉ C → ∀ s, s ≠ ∅ → probability (fun y => H i y ∧ atomSet k x y = s) ≤ probability (H i) * νB s)
    (W : ℚ) (hX : probability (fun b => history H b ∧ Guard (Event.terminal k ∘ b) (Event.terminal k x) ∧
        ¬ Covered (fun i => atomSet k x (b i))) ≤ probability (history H) * W) :
    probability (fun b => history H b ∧ Guard (Event.terminal k ∘ b) (Event.terminal k x)) ≤
      probability (history H) * (guardVal νC νB q C.card + W) := by
  have h1 := guard_cover_le k x H (fun i => if i ∈ C then νC else νB) hPos
    (fun i s => by by_cases h : i ∈ C <;> simp [h, hC0, hB0])
    (fun i => by by_cases h : i ∈ C <;> simp [h, hC1, hB1])
    (fun i s hs => by
      by_cases h : i ∈ C
      · simpa [h] using hleC i h s hs
      · simpa [h] using hleB i h s hs)
  rw [stSum_classes, ← historyProb] at h1
  have h2 : probability (fun b => history H b ∧ Guard (Event.terminal k ∘ b) (Event.terminal k x)) ≤
      probability (fun b => history H b ∧ Covered (fun i => atomSet k x (b i))) +
      probability (fun b => history H b ∧ Guard (Event.terminal k ∘ b) (Event.terminal k x) ∧
        ¬ Covered (fun i => atomSet k x (b i))) := by
    refine prob_or_le _ _ _ fun b hb => ?_
    by_cases hc : Covered (fun i => atomSet k x (b i))
    · exact Or.inl ⟨hb.1, hc⟩
    · exact Or.inr ⟨hb.1, hb.2, hc⟩
  calc probability (fun b => history H b ∧ Guard (Event.terminal k ∘ b) (Event.terminal k x))
      ≤ probability (history H) * guardVal νC νB q C.card + probability (history H) * W :=
        h2.trans (add_le_add h1 hX)
    _ = probability (history H) * (guardVal νC νB q C.card + W) := by ring

#print axioms guard_cover_le
#print axioms stSum_classes
#print axioms guard_base
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
