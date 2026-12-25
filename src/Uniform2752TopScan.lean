import Uniform2752TopNode

/-! The one-based HT3 heap of docs/archive/Uniform2753Frozen.md.
Positions 1 through 411 join their two children. Positions 412 through 823
are the 412 five-entry leaves. A short path goes from 5 to 14 to 144,
and a long path goes from 5 to 13 to 140 to 144. -/

namespace Uniform2752.Top
open Finset BigOperators ShrincsGolfCandidate.Match
set_option autoImplicit false

structure Row where
  modulus : ℕ
  child : ℕ
  target : ℕ

def row (j : ℕ) : Row :=
  if j < 2 then ⟨524288, 7183, 1⟩
  else if j < 4 then ⟨256, 1492, 7183⟩
  else if j < 8 then ⟨128, 543, 1492⟩
  else if j < 16 then ⟨56, 263, 543⟩
  else if j < 32 then ⟨32, 180, 263⟩
  else if j < 64 then ⟨16, 144, 180⟩
  else if j < 103 then ⟨16, 140, 144⟩
  else if j < 128 then ⟨1, 14, 144⟩
  else if j < 206 then ⟨1, 13, 140⟩
  else if j < 256 then ⟨1, 5, 14⟩
  else ⟨1, 5, 13⟩

def cap (j : ℕ) := if j < 412 then (row j).target else 5
abbrev Site := Fin 411
def spec (i : Site) := row (i.val + 1)
def Row.units (r : Row) := if r.modulus = 1 then 1 else 4

/- Each child supplies exactly the list length used at its parent.
At most four times that length is examined across both passes. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem schedule : ∀ i : Site,
    let j := i.val + 1
    let r := spec i
    (0 < r.modulus ∧ r.modulus ≤ 2^19) ∧ 4*r.child ≤ 2^15 ∧
    cap (2*j) = r.child ∧ cap (2*j+1) = r.child := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem tally :
    #{i : Site | (spec i).modulus ≠ 1} = 102 ∧
    #{i : Site | (spec i).modulus = 1} = 309 ∧
    (∑ i : Site, (spec i).units) = 717 := by decide +kernel

theorem tested (i : Site) :
    Tested (spec i).modulus (spec i).child (spec i).target (spec i).units := by
  unfold spec row
  split_ifs
  · exact tested_four (by decide) pair0
  · exact tested_four (by decide) pair1
  · exact tested_four (by decide) pair2
  · exact tested_four (by decide) pair3
  · exact tested_four (by decide) pair4
  · exact tested_four (by decide) pair5
  · exact tested_four (by decide) pair6
  all_goals exact tested_one (by decide)

/-- The selector may depend on previously observed information. Within
a join the examined addresses are distinct. The same address can be used
at other joins. Each join may split the common sample space differently. -/
structure Draw (Ω : Type) (i : Site) where
  N : ℕ
  wide : 2^119 ≤ N
  addresses : ℕ
  k : ℕ
  maximum : k ≤ 4*(spec i).child
  Prefix : Type
  finite : Fintype Prefix
  inhabited : Nonempty Prefix
  split : Ω ≃ Prefix × (Fin addresses → Fin N)
  loc : Prefix → Fin k ↪ Fin addresses
  left : Prefix → Finset (Fin k)
  right : Prefix → Finset (Fin k)

variable {Ω : Type} {i : Site}

/-- Charge a shortage only when the child lists were available. A failure
lower down the heap is charged at the join where the shortage occurred. -/
def Draw.short (x : Draw Ω i) (ω : Ω) : Prop :=
  let p := (x.split ω).1
  let r := spec i
  Disjoint (x.left p) (x.right p) ∧ r.child ≤ #(x.left p) ∧ r.child ≤ #(x.right p) ∧
    cntU (residue (schedule i).1.1) univ (x.left p) (x.right p)
      (fun j => (x.split ω).2 (x.loc p j)) < r.target

variable [Fintype Ω]

theorem pull {N k m : ℕ} [Nonempty (Fin N)] (loc : Fin k ↪ Fin m)
    (fail : (Fin k → Fin N) → Prop) :
    pr (fun h : Fin m → Fin N => fail (fun j => h (loc j))) = pr fail := by
  classical
  have bal : Bal (id : Fin N → Fin N) := fun y => by simp [filter_eq']
  exact ex_pull id bal loc loc.injective (fun f => if fail f then (1:ℝ) else 0)

theorem Draw.short_le (x : Draw Ω i) : pr x.short ≤ ((spec i).units : ℝ) / 2^142 := by
  classical
  let _ := x.finite
  have := x.inhabited
  have hn : 0 < x.N := lt_of_lt_of_le (by decide) x.wide
  have : Nonempty (Fin x.N) := ⟨⟨0, hn⟩⟩
  rw [← pr_equiv x.split.symm]
  apply pr_prod_le
  intro p
  simp only [short, Equiv.apply_symm_apply]
  by_cases ready : Disjoint (x.left p) (x.right p) ∧
      (spec i).child ≤ #(x.left p) ∧ (spec i).child ≤ #(x.right p)
  · obtain ⟨hd, hl, hr⟩ := ready
    simp only [hd, hl, hr, true_and]
    let fail (f : Fin x.k → Fin x.N) :=
      cntU (residue (schedule i).1.1) univ (x.left p) (x.right p) f < (spec i).target
    have eq := pull (x.loc p) fail
    have le := (tested i).local_bound x.wide (schedule i).1.1 (schedule i).1.2
      (x.maximum.trans (schedule i).2.1) _ _ hd hl hr
    exact le_trans (le_of_eq eq) le
  · rw [pr_congr (Q := fun _ => False) fun _ => by tauto]
    simp [pr]; positivity

theorem root_paid (x : ∀ i : Site, Draw Ω i) :
    pr (fun ω => ∃ i, (x i).short ω) ≤ 717 / 2^142 := by
  classical
  calc
    _ ≤ 𝔼 ω, ∑ i : Site, if (x i).short ω then (1 : ℝ) else 0 := by
      refine ex_le_ex fun ω => ?_
      split_ifs with h
      · obtain ⟨i, hi⟩ := h
        exact le_trans (by simp [hi])
          (single_le_sum (f := fun j => if (x j).short ω then (1 : ℝ) else 0)
            (fun _ _ => by split <;> norm_num) (mem_univ i))
      · exact sum_nonneg fun _ _ => by split <;> norm_num
    _ = ∑ i : Site, pr (x i).short := by rw [expect_sum_comm]; rfl
    _ ≤ ∑ i : Site, ((spec i).units : ℝ) / 2^142 := sum_le_sum fun i _ => (x i).short_le
    _ = _ := by rw [← sum_div, ← Nat.cast_sum, tally.2.2]; norm_num

#print axioms schedule
#print axioms tally
#print axioms tested
#print axioms pull
#print axioms Draw.short_le
#print axioms root_paid
end Uniform2752.Top
