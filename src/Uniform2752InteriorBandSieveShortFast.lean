import Uniform2752InteriorBandSieveShortRef

/-!
`short_sets()` by a pruned walk: `walk d l p z g` keeps a branch only while its
uncovered length so far, `g`, stays within `MAXG`, which no extension lowers.
`shortFast_eq : shortFast = shortSets`, in the same order.
-/

namespace Uniform2752InteriorBandSieveShortFast
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef

def walk : Nat → Nat → Nat → Bool → Nat → List (List Nat)
  | 0, l, _, _, g => if g + (width - hiOf l) ≤ MAXG then [[]] else []
  | d + 1, l, p, z, g => (if g + (width - hiOf l) ≤ MAXG then [[]] else []) ++
      (List.range NA).flatMap fun j =>
        if ok l p z j = true ∧ g + (lo j - hiOf l) ≤ MAXG then
          (walk d (j + 1) (childPrior1 l) (z || age j == 0) (g + (lo j - hiOf l))).map (j :: ·)
        else []

def shortFast : List (List Nat) := walk MAXM 0 0 false 0

theorem hiOf_succ (j : Nat) : hiOf (j + 1) = hi j := by simp [hiOf]

theorem filter_cons_map (j : Nat) (P : List Nat → Bool) (C : List (List Nat)) :
    (C.map (j :: ·)).filter P = (C.filter fun c => P (j :: c)).map (j :: ·) := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    simp only [List.map_cons, List.filter_cons]
    split <;> simp [ih]

theorem walk_eq : ∀ d l p z g, walk d l p z g =
    (chains d l p z).filter fun c => decide (g + gapFrom (hiOf l) c ≤ MAXG) := by
  intro d
  induction d with
  | zero =>
    intro l p z g
    simp only [walk, chains, List.filter_cons, List.filter_nil, gapFrom]
    by_cases h : g + (width - hiOf l) ≤ MAXG <;> simp [h]
  | succ d ih =>
    intro l p z g
    simp only [walk, chains, List.filter_cons, gapFrom, List.filter_flatMap]
    have hb : (if g + (width - hiOf l) ≤ MAXG then [([] : List Nat)] else []) ++
        (List.range NA).flatMap (fun j => if ok l p z j = true ∧ g + (lo j - hiOf l) ≤ MAXG then
          (walk d (j + 1) (childPrior1 l) (z || age j == 0) (g + (lo j - hiOf l))).map (j :: ·) else []) =
        (if decide (g + (width - hiOf l) ≤ MAXG) = true then [] :: (List.range NA).flatMap (fun j =>
          List.filter (fun c => decide (g + gapFrom (hiOf l) c ≤ MAXG))
            (if ok l p z j = true then (chains d (j + 1) (childPrior1 l) (z || age j == 0)).map (j :: ·) else []))
        else (List.range NA).flatMap (fun j =>
          List.filter (fun c => decide (g + gapFrom (hiOf l) c ≤ MAXG))
            (if ok l p z j = true then (chains d (j + 1) (childPrior1 l) (z || age j == 0)).map (j :: ·) else []))) := by
      have hf : ∀ j, (if ok l p z j = true ∧ g + (lo j - hiOf l) ≤ MAXG then
          (walk d (j + 1) (childPrior1 l) (z || age j == 0) (g + (lo j - hiOf l))).map (j :: ·) else []) =
          List.filter (fun c => decide (g + gapFrom (hiOf l) c ≤ MAXG))
            (if ok l p z j = true then (chains d (j + 1) (childPrior1 l) (z || age j == 0)).map (j :: ·) else []) := by
        intro j
        by_cases hok : ok l p z j = true
        · rw [if_pos hok, filter_cons_map]
          simp only [gapFrom]
          by_cases hg : g + (lo j - hiOf l) ≤ MAXG
          · rw [if_pos ⟨hok, hg⟩, ih]
            simp only [hiOf_succ, Nat.add_assoc]
            exact congrArg _ (List.filter_congr (fun _ _ => rfl))
          · rw [if_neg (fun h => hg h.2)]
            symm
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨c, hc, _⟩ := hx
            rw [List.mem_filter] at hc
            have := of_decide_eq_true hc.2
            omega
        · rw [if_neg (fun h => hok h.1), if_neg hok, List.filter_nil]
      simp only [hf]
      by_cases h : g + (width - hiOf l) ≤ MAXG <;> simp [h]
    exact hb

theorem shortFast_eq : shortFast = shortSets := by
  rw [shortFast, walk_eq]
  simp only [shortSets, gapOf, hiOf, if_pos, Nat.zero_add]
  exact List.filter_congr (fun _ _ => rfl)

end Uniform2752InteriorBandSieveShortFast
