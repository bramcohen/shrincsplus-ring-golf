import Uniform2752InteriorJ3KeySweep

/-! The packed entries of one key `(m, eta)` (InteriorLoadBound2752 section 5.1):
the feasible profiles of the descending gap list, each with its packed level
vector. Feasibility does not depend on the rate, so the reference profile list at
every rate has the same gaps (`profilesFor_eq`). `entries_packs`: each entry packs
the reference levels; `entries_desc`: the gaps decrease. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveRef

def seqO : List (Option Nat) → Option (List Nat)
  | [] => some []
  | some a :: l => (seqO l).map (a :: ·)
  | none :: _ => none

theorem seqO_spec : ∀ (l : List (Option Nat)) (l' : List Nat), seqO l = some l' →
    l'.length = l.length ∧ ∀ jj < l.length, l.getD jj none = some (l'.getD jj 0) := by
  intro l
  induction l with
  | nil => intro l' h; cases h; simp
  | cons x l ih =>
    intro l' h
    cases x with
    | none => cases h
    | some a =>
      simp only [seqO, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih t ht
      refine ⟨by simp [h1], fun jj hj => ?_⟩
      cases jj with
      | zero => rfl
      | succ jj => simpa using h2 jj (by simpa using hj)

/-- The demand of a profile. -/
def demand (caps0 g eta' : Nat) : Int := 4 * g - (caps0 / 4 : Nat) - 4 * eta'

def Feas (q m : Nat) (c : Int) : Prop := ¬ (q < m ∨ (8 * (q - m) : Int) < c)

instance (q m : Nat) (c : Int) : Decidable (Feas q m c) := by unfold Feas; infer_instance

/-- The gaps of the profiles of a key. -/
def keyGaps (q caps0 m eta' : Nat) : List Nat :=
  if q < m then [] else
  (gapList m eta').reverse.filter fun g => !(decide (m ≤ MAXM ∧ g ≤ MAXG)) && decide (Feas q m (demand caps0 g eta'))

theorem filterMap_eq {α β : Type} (f : α → Option β) (p : α → Bool) (h : α → β)
    (hf : ∀ a, f a = if p a then some (h a) else none) :
    ∀ l : List α, l.filterMap f = (l.filter p).map h := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, hf a, List.filter_cons]
    by_cases hp : p a <;> simp [hp, ih]

theorem profilesFor_eq (q r : Nat) (caps : List Nat) (m eta' : Nat) :
    profilesFor q r caps m eta' =
      (keyGaps q (caps.getD 0 0) m eta').map fun g =>
        (g, (small q r m (demand (caps.getD 0 0) g eta') g).getD (0, 0, 0, 0)) := by
  unfold profilesFor keyGaps
  split
  · rfl
  · apply filterMap_eq
    intro g
    by_cases h1 : m ≤ MAXM ∧ g ≤ MAXG
    · simp [h1]
    · simp only [h1, if_false, decide_false, Bool.not_false, Bool.true_and]
      unfold small
      by_cases h2 : Feas q m (demand (caps.getD 0 0) g eta')
      · rw [decide_eq_true h2, if_pos rfl]
        have h3 := h2
        unfold Feas demand at h3
        dsimp only
        rw [if_neg h3, if_neg (show ¬(q < m ∨ (8 * (q - m) : Int) < demand (caps.getD 0 0) g eta') from h2)]
        rfl
      · rw [decide_eq_false h2]
        have h3 := h2
        unfold Feas demand at h3
        rw [not_not] at h3
        dsimp only
        rw [if_pos h3]
        rfl

end Uniform2752InteriorJ3
