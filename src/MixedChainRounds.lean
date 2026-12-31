import VerificationChainCounts

/-! Count exactly how often the nine absorbing chains can need a
pair selection in the 2,752 schedule. The verifier must accept at least
the covering words. Only the signer may use the two-start limit. -/

namespace Alias29.U2752.VerifyChains.Mixed
open Uniform2752.CountScreen (layer newV newNX unrank unrank_ok rank rank_ok)
open Uniform2753.CountScreen (Row starts)
open Finset
set_option autoImplicit false

abbrev Words := (i : Fin 4) → (layer i.val).Word

def front {r : Row} (d : r.Word) := ∑ j : Fin r.plain, d (j.castAdd 9)
def back {r : Row} (d : r.Word) := ∑ j : Fin 9, d (Fin.natAdd r.plain j)

theorem total {r : Row} {d : r.Word} (h : r.Valid d) : front (r:=r) d + back (r:=r) d = r.target :=
  (Fin.sum_univ_add d).symm.trans h.2

/-- With all digits at their maxima, each contributes width - 1.
Every digit below its maximum removes at least one round. -/
theorem limits {r : Row} {d : r.Word} (h : r.Valid d) :
    back (r:=r) d ≤ 9 * (r.width - 1) ∧
    back (r:=r) d ≤ 9 * (r.width - 2) + starts r.widths d := by
  have eq (j : Fin 9) : r.widths (Fin.natAdd r.plain j) = r.width := by
    rw [Row.widths, Fin.append_right]
    rfl
  have lt (j : Fin 9) : d (Fin.natAdd r.plain j) < r.width := (eq j) ▸ h.1 _
  let add (k : Fin (r.plain + 9)) := if d k = r.widths k - 1 then 1 else 0
  have count : ∑ k, add k = starts r.widths d := by simp [add, starts, Finset.sum_boole]
  rw [Fin.sum_univ_add add] at count
  have fixed (w : Nat) : (∑ _ : Fin 9, w) = 9*w := by simp
  constructor
  · rw [← fixed]
    exact sum_le_sum fun j _ => Nat.le_sub_one_of_lt (lt j)
  · have step (j : Fin 9) : d (Fin.natAdd r.plain j) ≤
        r.width - 2 + add (Fin.natAdd r.plain j) := by
      have := lt j
      unfold add
      rw [eq]
      split <;> omega
    have e := sum_le_sum (s := univ) (fun j _ => step j)
    rw [sum_add_distrib, fixed] at e
    unfold back
    omega

def limit (strict : Bool) (i : Fin 4) :=
  let r := layer i.val
  min r.target (if strict then 9*(r.width - 2) + 2 else 9*(r.width - 1))

def Valid (strict : Bool) (u : Words) :=
  ∀ i, let r := layer i.val
       r.Valid (u i) ∧ (strict = true → starts r.widths (u i) ≤ 2)

def rounds (u : Words) := ∑ i : Fin 4, back (r := layer i.val) (u i)

def ceiling (strict : Bool) := if strict then 1611 else 1625

theorem limits_eq : ∀ strict : Bool, (∑ i, limit strict i) = ceiling strict ∧
    [limit strict 0, limit strict 1, limit strict 2, limit strict 3] =
      if strict then [435,371,434,371] else [435,378,434,378] := by decide +kernel

theorem bound {u : Words} {strict : Bool} (h : Valid strict u) :
    rounds u ≤ ceiling strict := by
  rw [← (limits_eq strict).1]
  apply sum_le_sum
  intro i _
  obtain ⟨valid, screen⟩ := h i
  have amount := total valid
  obtain ⟨base, starts_le⟩ := limits valid
  unfold limit
  dsimp only
  split
  · rename_i e
    have := screen e
    omega
  · omega

/-- The two even layers fit the entire target in the tail. On HT1 and
HT3 the nine tail digits are 42 on the wide rows. For the strict test
leave two of them at 42, lower the other seven to 41 and put the
difference in the first plain digit. -/
def exampleWord (strict : Bool) : Words := fun i j =>
  let r := layer i.val
  if j.val < r.plain then
    if j.val = 0 then r.target - limit strict i else 0
  else if i.val % 2 = 0 then
    if j.val = r.plain then r.target - 8*48 else 48
  else if strict ∧ r.plain + 2 ≤ j.val then 41 else 42

theorem attained : ∀ strict : Bool, rounds (exampleWord strict) = ceiling strict ∧
    ∀ i : Fin 4, let r := layer i.val
                 let d := exampleWord strict i
                 r.Valid d ∧ r.Covers d ∧ (strict = true → r.Screened d) := by
  unfold Row.Valid Row.Covers
  decide +kernel

theorem sharp (strict : Bool) :
    ∃ ranks : Fin 4 → Nat, (∀ i, ranks i < newNX i.val) ∧
      let u : Words := fun i => unrank (layer i.val) (ranks i)
      rounds u = ceiling strict ∧ ∀ i : Fin 4, (layer i.val).Covers (u i) ∧
        (strict = true → (layer i.val).Screened (u i)) := by
  let f : Fin 4 → Nat := fun i => rank (layer i.val) (exampleWord strict i)
  have inv (i : Fin 4) := rank_ok i.isLt _ ((attained strict).2 i).1
  refine ⟨f, fun i => (inv i).1, ?_⟩
  have h : (fun i : Fin 4 => unrank (layer i.val) (f i)) = exampleWord strict :=
    funext fun i => (inv i).2
  dsimp only
  rw [h]
  refine ⟨(attained strict).1, fun i => ?_⟩
  rw [show unrank (layer i.val) (f i) = exampleWord strict i from (inv i).2]
  exact ((attained strict).2 i).2

#print axioms total
#print axioms limits
#print axioms limits_eq
#print axioms bound
#print axioms attained
#print axioms sharp
end Alias29.U2752.VerifyChains.Mixed
