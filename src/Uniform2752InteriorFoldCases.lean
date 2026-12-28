import Uniform2752InteriorFoldSpill

/-! Statement and proofs; built by the lead before landing.

InteriorFold plan §§2, 4, 6 (docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md), the case sum on
`A`. A case `(triple, e, j)` is a branch (`true` = triple), a first covering limit `e` in
`limits q = [1, 2, 3, 6, 12 below q] ++ [q]` and a date `j`, with `5-k ≤ j ≤ 27` on triples
(`s₀ - 2`, `s₀ = 7-k`) and `1 ≤ j ≤ 27` otherwise (`cases`, 21,114 in all: `cases_card`).

* `hcs_of_cases`: if the indicator of `D ∧ A` is dominated by a sum of nonnegative case schedules,
  each schedule averages to at most `X c / (u^q · 2^200)`, and each case's ticks satisfy
  `W · X c / (u^q · 2^200) ≤ ticks c`, then `W · prob q (D ∧ A) ≤ ∑ ticks`: the hypothesis `hcs` of
  `joint_of_rows` at `cs = ∑_{c ∈ cases} ticks c`.
* `joint_of_cases`: `joint_fold` with `sp = spillTicks` (proved) and the case form of `hcs`; the
  remaining arithmetic premise is `∑ spill + ∑ case ticks ≤ 2239234048`.

Named hypotheses: the helper sets (as in `joint_of_rows`), the schedules with their domination
(§3), the per-case averages (§§4–5) and the per-case tick checks (§5.4). Jointly satisfiable:
`A` always false makes every schedule `0` admissible, with `X = 0` and `ticks = 0`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold

/-- The first covering limits at load `q`. -/
def limits (q : ℕ) : List ℕ := ([1, 2, 3, 6, 12].filter (· < q)) ++ [q]

/-- The triple cases of a pair. -/
def tripleCases (k : Fin 3) (q : ℕ) : Finset (Bool × ℕ × ℕ) :=
  ((limits q).toFinset ×ˢ Ico (5 - k.val) 28).map ⟨fun x => (true, x), fun _ _ h => by
      simpa using h⟩

/-- The other cases of a pair. -/
def otherCases (q : ℕ) : Finset (Bool × ℕ × ℕ) :=
  ((limits q).toFinset ×ˢ Ico 1 28).map ⟨fun x => (false, x), fun _ _ h => by simpa using h⟩

/-- The cases of a pair: branch, limit, date. -/
def cases (k : Fin 3) (q : ℕ) : Finset (Bool × ℕ × ℕ) :=
  (tripleCases k q).disjUnion (otherCases q) (by
    rw [Finset.disjoint_left]
    intro c h1 h2
    unfold tripleCases at h1
    unfold otherCases at h2
    rw [Finset.mem_map] at h1 h2
    obtain ⟨x, -, rfl⟩ := h1
    obtain ⟨y, -, hy⟩ := h2
    exact Bool.false_ne_true (congrArg Prod.fst hy))

theorem cases_card_eq (k : Fin 3) (q : ℕ) :
    (cases k q).card = (limits q).toFinset.card * (28 - (5 - k.val)) + (limits q).toFinset.card * 27 := by
  rw [cases, card_disjUnion, tripleCases, otherCases, card_map, card_map, card_product,
    card_product, Nat.card_Ico, Nat.card_Ico]

theorem limits_card : ∀ i : Fin 28, (limits (i.val+1)).toFinset.card = (limits (i.val+1)).length := by
  decide

theorem cases_card : ∑ k : Fin 3, ∑ i : Fin 28,
    (if 4 ≤ i.val + 1 then (cases k (i.val+1)).card else 0) = 21114 := by
  simp only [cases_card_eq, limits_card]
  decide

/-- `hcs` of `joint_of_rows` from case schedules at one pair. -/
theorem hcs_of_cases (k : Fin 3) (q : ℕ) (A : Bucket q → Ticket → Prop)
    (sched : Bool × ℕ × ℕ → Bucket q → Ticket → ℚ)
    (pos : ∀ c ∈ cases k q, ∀ a r, 0 ≤ sched c a r)
    (dom : ∀ a r, interiorD k q a r → A a r → 1 ≤ ∑ c ∈ cases k q, sched c a r)
    (X ticks : Bool × ℕ × ℕ → ℚ)
    (hX : ∀ c ∈ cases k q,
      avg (fun a : Bucket q => avg (fun r : Ticket => sched c a r)) ≤
        X c / ((16 * 2^k.val : ℚ)^q * 2^200))
    (hT : ∀ c ∈ cases k q, W k q * (X c / ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ ticks c) :
    W k q * prob q (fun a r => interiorD k q a r ∧ A a r) ≤ ∑ c ∈ cases k q, ticks c := by
  have hp : prob q (fun a r => interiorD k q a r ∧ A a r) ≤
      ∑ c ∈ cases k q, avg (fun a : Bucket q => avg (fun r : Ticket => sched c a r)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with h
    · exact dom a r h.1 h.2
    · exact sum_nonneg fun c hc => pos c hc a r
  have w := W_nonneg k q
  calc W k q * prob q (fun a r => interiorD k q a r ∧ A a r)
      ≤ W k q * ∑ c ∈ cases k q, X c / ((16 * 2^k.val : ℚ)^q * 2^200) :=
        mul_le_mul_of_nonneg_left (hp.trans (sum_le_sum hX)) w
    _ = ∑ c ∈ cases k q, W k q * (X c / ((16 * 2^k.val : ℚ)^q * 2^200)) := mul_sum _ _ _
    _ ≤ ∑ c ∈ cases k q, ticks c := sum_le_sum hT

/-- `totalCost exactRows ≤ 4271/2` from the case schedules at every pair and the tick sum. -/
theorem joint_of_cases (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
    (B₁ B₂ : (k : Fin 3) → (n : ℕ) → Ticket → Fin n → Finset Ticket)
    (B₃ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 10 → Fin n → Finset Ticket)
    (B₄ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 11 → Fin n → Finset Ticket)
    (h₁ : ∀ k n r l, ((B₁ k n r l).card : ℚ) ≤ Fintype.card Ticket * (1 / ((16 * 2^k.val : ℕ) : ℚ)))
    (h₂ : ∀ k n r l, ((B₂ k n r l).card : ℚ) ≤
      Fintype.card Ticket * (1 / (16 * ((16 * 2^k.val : ℕ) : ℚ))))
    (h₃ : ∀ k n r b l, ((B₃ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048))
    (h₄ : ∀ k n r b l, ((B₄ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024))
    (cover : ∀ k n a r, ¬ A k n a r →
      34 ≤ (_root_.Uniform2752.Spill.hits (B₁ k n r) a).card ∨
      19 ≤ (_root_.Uniform2752.Spill.hits (B₂ k n r) a).card ∨
      (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ k n r b) a).card) ∨
      ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ k n r b) a).card)
    (sched : (k : Fin 3) → (n : ℕ) → Bool × ℕ × ℕ → Bucket n → Ticket → ℚ)
    (pos : ∀ k n, ∀ c ∈ cases k n, ∀ a r, 0 ≤ sched k n c a r)
    (dom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → A k (i.val+1) a r →
        1 ≤ ∑ c ∈ cases k (i.val+1), sched k (i.val+1) c a r)
    (X ticks : Fin 3 → ℕ → Bool × ℕ × ℕ → ℚ)
    (hX : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ c ∈ cases k (i.val+1),
      avg (fun a : Bucket (i.val+1) => avg (fun r : Ticket => sched k (i.val+1) c a r)) ≤
        X k (i.val+1) c / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200))
    (hT : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ c ∈ cases k (i.val+1),
      W k (i.val+1) * (X k (i.val+1) c / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200)) ≤
        ticks k (i.val+1) c)
    (total : ∑ k : Fin 3, ∑ i : Fin 28, (if 4 ≤ i.val + 1 then
      (spillTicks k (i.val+1) : ℚ) + ∑ c ∈ cases k (i.val+1), ticks k (i.val+1) c else 0)
        ≤ 2239234048) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 :=
  joint_fold A B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄ cover (fun k q => (spillTicks k q : ℚ))
    (fun k q => ∑ c ∈ cases k q, ticks k q c) spill_ceil
    (fun k i hq => hcs_of_cases k (i.val+1) (A k (i.val+1)) (sched k (i.val+1)) (pos k _)
      (dom k i hq) (X k (i.val+1)) (ticks k (i.val+1)) (hX k i hq) (hT k i hq)) total

#print axioms cases_card
#print axioms hcs_of_cases
#print axioms joint_of_cases

end InteriorFold
end
end Short2755.Primary.RootGame.Alias29.Reentry
