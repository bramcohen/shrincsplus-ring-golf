import Uniform2752Trees

/-! Place the candidate joins at their actual binary addresses. At depth d
the left subtree occupies the first half of the positions and the right
subtree the second half. A modulus-one join has no shortage certificate. -/

namespace Uniform2752.Trees
open JoinTails Finset
set_option autoImplicit false

namespace Shape

/-- Look up a charged join by depth and horizontal index, numbering from
zero on the left. Only indices less than 2^d are used. -/
def chargedAt : Shape → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | .leaf _, _, _ => none
  | .join m n t _ _, 0, _ => if m = 1 then none else some (m, n, t)
  | .join _ _ _ a b, d+1, k =>
    if k < 2^d then a.chargedAt d k else b.chargedAt d (k - 2^d)

/-- Every output cap is positive and every charged join lies in one of
the first h levels. Full joins may extend arbitrarily far below them. -/
def bounded : Shape → ℕ → Bool
  | .leaf _, _ => true
  | .join m _ t a b, h =>
    decide (0 < t) && (m == 1 || decide (0 < h)) &&
      a.bounded (h-1) && b.bounded (h-1)

theorem depth_lt {s : Shape} {h d k : ℕ} {u : ℕ × ℕ × ℕ}
    (bound : s.bounded h = true) (atPos : s.chargedAt d k = some u) : d < h := by
  induction s generalizing d k h with
  | leaf => simp [chargedAt] at atPos
  | join m n t a b ha hb =>
    simp only [bounded, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at bound
    obtain ⟨⟨⟨_, hm⟩, la⟩, lb⟩ := bound
    cases d with
    | zero => exact hm.resolve_left (fun e => by simp [chargedAt, e] at atPos)
    | succ d =>
      rw [chargedAt] at atPos
      split at atPos
      · have := ha la atPos
        omega
      · have := hb lb atPos
        omega

end Shape

def profile (i : Fin 3) (d : Fin 8) :=
  ((moduli i).get d, (widths i).get d.succ, (widths i).get d.castSucc)

/-- The shortened HT1 subtree replaces the final eight depth-seven
tests by full joins. The other two trees use all 255 positions. -/
def active (i : Fin 3) (j : Site) : Bool :=
  !(i == 1 && j.1 == 7 && decide (120 ≤ j.2.val))

def sites (i : Fin 3) := univ.filter (active i ·)

theorem bounded_ht : ∀ i : Fin 3, (ht i).bounded 8 = true := by decide +kernel

theorem layout : ∀ (i : Fin 3) (d : Fin 8) (k : Fin (2^d.val)),
    (ht i).chargedAt d.val k.val =
      if active i ⟨d, k⟩ then some (profile i d) else none := by
  decide +kernel

theorem sites_size : ∀ i : Fin 3, (sites i).card = charges i := by decide +kernel

theorem at_site (i : Fin 3) (j : sites i) :
    (ht i).chargedAt j.val.1.val j.val.2.val = some (profile i j.val.1) := by
  rw [layout, if_pos (mem_filter.mp j.property).2]

/-- Every charged node has a site with the exact modulus and both widths. -/
theorem site_of {i : Fin 3} {d k : ℕ} {u : ℕ × ℕ × ℕ}
    (hk : k < 2^d) (atPos : (ht i).chargedAt d k = some u) :
    ∃ j : sites i, j.val.1.val = d ∧ j.val.2.val = k ∧ profile i j.val.1 = u := by
  let e : Fin 8 := ⟨d, Shape.depth_lt (bounded_ht i) atPos⟩
  let p : Fin (2^e.val) := ⟨k, hk⟩
  have f := layout i e p
  rw [atPos] at f
  split at f
  · rename_i h
    exact ⟨⟨⟨e, p⟩, mem_filter.mpr ⟨mem_univ _, h⟩⟩, rfl, rfl, Option.some.inj f.symm⟩
  · contradiction

#print axioms bounded_ht
#print axioms layout
#print axioms sites_size
#print axioms at_site
#print axioms site_of
end Uniform2752.Trees
