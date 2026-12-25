import Uniform2752TreeSites

/-! Tree output counts from match counts at charged sites. Leaves supply
their declared widths. A parent aborts on a short child and otherwise
keeps up to its cap. At modulus one every child pair matches. -/

namespace Uniform2752.Trees
open JoinTails
set_option autoImplicit false

namespace Shape

/-- Match counts by depth and position. The slots under the right
child start halfway through each level of this subtree. -/
abbrev Matches := ℕ → ℕ → ℕ

def lhs (f : Matches) : Matches := fun d k => f (d+1) k
def rhs (f : Matches) : Matches := fun d k => f (d+1) (2^d + k)

def supply : Shape → Matches → ℕ
  | .leaf n, _ => n
  | .join m n t a b, f =>
    if a.supply (lhs f) = n ∧ b.supply (rhs f) = n then
      min t (if m = 1 then n * n else f 0 0)
    else 0

def Enough (s : Shape) (f : Matches) : Prop :=
  ∀ d k m n t, k < 2^d → s.chargedAt d k = some (m, n, t) → t ≤ f d k

theorem enough_join {a b : Shape} {m n t : ℕ} {f : Matches} :
    (join m n t a b).Enough f ↔
      (m ≠ 1 → t ≤ f 0 0) ∧ a.Enough (lhs f) ∧ b.Enough (rhs f) := by
  constructor
  · intro all
    refine ⟨fun h => all 0 0 m n t (by decide) (by simp [chargedAt, h]), ?_, ?_⟩
    · intro d k u v w hk atPos
      exact all (d+1) k u v w (by rw [pow_succ]; omega)
        (by rw [chargedAt, if_pos hk]; exact atPos)
    · intro d k u v w hk atPos
      exact all (d+1) (2^d + k) u v w (by rw [pow_succ]; omega)
        (by rw [chargedAt, if_neg (by omega), Nat.add_sub_cancel_left]; exact atPos)
  · rintro ⟨root, left, right⟩ d k u v w hk atPos
    cases d with
    | zero =>
      simp only [pow_zero] at hk
      have : k = 0 := by omega
      subst k
      rw [chargedAt] at atPos
      split at atPos
      · contradiction
      · rename_i h
        cases atPos
        exact root h
    | succ d =>
      rw [chargedAt] at atPos
      rw [pow_succ] at hk
      split at atPos
      · exact left d k u v w (by omega) atPos
      · have h := right d (k - 2^d) u v w (by omega) atPos
        rwa [rhs, Nat.add_sub_of_le (by omega)] at h

theorem supply_le (s : Shape) (f : Matches) : s.supply f ≤ s.out := by
  cases s with
  | leaf => exact le_rfl
  | join => rw [supply, out]; split
            · exact min_le_left _ _
            · exact Nat.zero_le _

/-- Exact success criterion. Positive caps propagate missing inputs all
the way to the root. The full-join test works also at equality. -/
theorem supply_eq {s : Shape} (ok : s.valid = true) {h : ℕ}
    (bound : s.bounded h = true) (f : Matches) :
    s.supply f = s.out ↔ s.Enough f := by
  induction s generalizing f h with
  | leaf => simp [supply, out, Enough, chargedAt]
  | join m n t a b ha hb =>
    simp only [valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨_, ea⟩, eb⟩, _⟩, full⟩, va⟩, vb⟩ := ok
    simp only [bounded, Bool.and_eq_true, decide_eq_true_eq] at bound
    obtain ⟨⟨⟨positive, _⟩, ba⟩, bb⟩ := bound
    rw [supply, out, enough_join, ← ha va ba, ← hb vb bb, ea, eb]
    split
    · rename_i ready
      rw [min_eq_left_iff]
      by_cases hm : m = 1
      · have hcap := full.resolve_left (not_not.mpr hm)
        simp [hm, hcap, ready]
      · simp [hm, ready]
    · rename_i blocked
      simp [positive.ne, blocked]

end Shape

variable {i : Fin 3}

/-- Counts on the charged sites only. No value is needed for a full
join or a missing position. -/
def read (matchesAt : sites i → ℕ) : Shape.Matches := fun d k =>
  if hd : d < 8 then
    if hk : k < 2^d then
      let j : Site := ⟨⟨d, hd⟩, ⟨k, hk⟩⟩
      if hj : j ∈ sites i then matchesAt ⟨j, hj⟩ else 0
    else 0
  else 0

theorem read_site (x : sites i → ℕ) (j : sites i) :
    read x j.val.1.val j.val.2.val = x j := by
  rw [read, dif_pos j.val.1.isLt, dif_pos j.val.2.isLt, dif_pos j.property]

def root (x : sites i → ℕ) := (ht i).supply (read x)

theorem root_eq (x : sites i → ℕ) :
    root x = (CountScreen.data (i.val + 1)).offers ↔
      ∀ j : sites i, (widths i).get j.val.1.castSucc ≤ x j := by
  rw [root, ← root_offers, ← out_ht, Shape.supply_eq (valid_ht i) (bounded_ht i)]
  constructor
  · intro h j
    rw [← read_site x j]
    exact h _ _ _ _ _ j.val.2.isLt (at_site i j)
  · intro h d k m n t hk atPos
    obtain ⟨j, rfl, rfl, ht⟩ := site_of hk atPos
    rw [read_site]
    have cap : (widths i).get j.val.1.castSucc = t := congrArg (fun z => z.2.2) ht
    rw [← cap]
    exact h j

/-- Missing the offer count is precisely a local shortage at some
charged join. No assumption about the distribution of match counts. -/
theorem root_short (x : sites i → ℕ) :
    root x < (CountScreen.data (i.val + 1)).offers ↔
      ∃ j : sites i, x j < (widths i).get j.val.1.castSucc := by
  have le : root x ≤ (CountScreen.data (i.val + 1)).offers := by
    rw [← root_offers, ← out_ht]
    exact Shape.supply_le _ _
  rw [lt_iff_le_and_ne, and_iff_right le, ne_eq, root_eq, not_forall]
  simp only [not_le]

open ShrincsGolfCandidate.Match

variable {a N : ℕ}

/-- One pair of disjoint child sets of the required sizes per charged
join. Different sites can use the same addresses. -/
abbrev Inputs (i : Fin 3) (a : ℕ) := (j : sites i) → Fixed i j.val.1 a

def output (x : Inputs i a) (ω : Fin a → Fin N) := root (i := i) fun j =>
  cntS (fun z : Fin N => z.val % (moduli i).get j.val.1) (x j).left (x j).right ω

theorem output_short (x : Inputs i a) (ω : Fin a → Fin N) :
    output x ω < (CountScreen.data (i.val + 1)).offers ↔
      ∃ j, (x j).short ω := by
  rw [output, root_short]
  rfl

theorem shortage_le (x : Inputs i a) (hN : 2^119 ≤ N) :
    pr (fun ω : Fin a → Fin N => output x ω < (CountScreen.data (i.val + 1)).offers) ≤
      1 / 2 ^ (exponent i - 8) := by
  rw [pr_congr (output_short x)]
  exact Fixed.any_short_le (sites i) x hN

/-- A cover of root shortages together with a separately bounded event.
The incomplete-block remainder is handled by the fixed-set reduction. -/
def cover (x : Inputs i a) (hN : 2^119 ≤ N)
    (other : (Fin a → Fin N) → Prop) (h : pr other ≤ 1 / 2^86) :
    Cover i (fun ω => output x ω < (CountScreen.data (i.val + 1)).offers ∨ other ω) :=
  Fixed.cover (sites i) x hN _ other h fun ω => Or.imp (output_short x ω).mp id

#print axioms Shape.supply_eq
#print axioms read_site
#print axioms root_eq
#print axioms root_short
#print axioms output_short
#print axioms shortage_le
#print axioms cover
end Uniform2752.Trees
