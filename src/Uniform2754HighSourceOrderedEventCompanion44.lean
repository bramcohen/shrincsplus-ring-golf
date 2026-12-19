import Uniform2754HighSourceOrderedEventAtomLeaf
/-!
The companion law of the tail (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

A helper `y` of a box `Hi` that is on the target's site at date 44 has terminal end `<site, turn 44, turn 45, word>` with the site equal to the target's.  Its atom set is therefore a function of `(turn y 44, turn y 45, rank y)` alone.

* `lastOf`, `compEnd`, `compAtoms` : that function, against the target's terminal end.
* `compLaw k x s` : the uniform law of the atom set over `Bool x Bool x Fin 255` (the model's companion counts `cnt`, for the target word of `x`).
* `compLaw_sum` : it sums to 1.
* `comp_law` : if `Hi` implies the site at 44 is the target's and `(turn 44, turn 45, rank)` is uniform and independent of `Hi` (`hind`, the bit-independence leaf), then `P(Hi and atomSet y = s) = P(Hi) * compLaw s`: the hypothesis `hleC` of `guard_base` with equality.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- The terminal word of a rank (as `Event.last` reads it). -/
def lastOf (r : Fin 255) := PhysicalRanks.word (PhysicalRanks.rankEquiv.symm r).1

/-- The terminal end of a helper on the target's site at 44, with turns `u`, `v` and rank `r`. -/
def compEnd (k : Fin 3) (x : Ticket) (u v : Bool) (r : Fin 255) : End :=
  ⟨(Event.terminal k x).x, u, v, lastOf r⟩

def atomSetE (a b : End) : Finset (Fin 3) :=
  Finset.univ.filter fun i =>
    if i.val = 0 then GuardS a b else if i.val = 1 then GuardT a b else GuardR a b

theorem atomSet_eq (k : Fin 3) (x y : Ticket) :
    atomSet k x y = atomSetE (Event.terminal k y) (Event.terminal k x) := rfl

def compAtoms (k : Fin 3) (x : Ticket) (τ : Bool × Bool × Fin 255) : Finset (Fin 3) :=
  atomSetE (compEnd k x τ.1 τ.2.1 τ.2.2) (Event.terminal k x)

/-- The uniform law of the atom set of a companion. -/
def compLaw (k : Fin 3) (x : Ticket) (s : Finset (Fin 3)) : ℚ :=
  ((Finset.univ.filter fun τ : Bool × Bool × Fin 255 => compAtoms k x τ = s).card : ℚ) / 1020

theorem compLaw_nonneg (k : Fin 3) (x : Ticket) (s : Finset (Fin 3)) : 0 ≤ compLaw k x s :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem compLaw_sum (k : Fin 3) (x : Ticket) : ∑ s : Finset (Fin 3), compLaw k x s = 1 := by
  unfold compLaw
  rw [← Finset.sum_div]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Bool × Bool × Fin 255))) (t := (Finset.univ : Finset (Finset (Fin 3))))
    (f := compAtoms k x) (fun _ _ => Finset.mem_univ _)
  have hc : (Finset.univ : Finset (Bool × Bool × Fin 255)).card = 1020 := by
    simp [Finset.card_univ, Fintype.card_prod]
  rw [hc] at h
  rw [← Nat.cast_sum, ← h]
  norm_num

variable (k : Fin 3) (x : Ticket)

theorem comp_end (y : Ticket) (hon : (Event.path k y).site 44 = (Event.path k x).site 44) :
    Event.terminal k y = compEnd k x (Event.turn y 44) (Event.turn y 45) (Paths.splitRanks y.2).2 := by
  show (⟨(Event.path k y).site 44, (Event.path k y).dir 44, (Event.path k y).dir 45, Event.last y⟩ : End) =
    ⟨(Event.path k x).site 44, Event.turn y 44, Event.turn y 45, lastOf (Paths.splitRanks y.2).2⟩
  rw [hon]
  rfl

/-- **The companion law.** -/
theorem comp_law {Hi : Ticket → Prop}
    (hon : ∀ y, Hi y → (Event.path k y).site 44 = (Event.path k x).site 44)
    (hind : ∀ τ : Bool × Bool × Fin 255,
      probability (fun y => Hi y ∧ (Event.turn y 44, Event.turn y 45, (Paths.splitRanks y.2).2) = τ) =
        probability Hi / 1020)
    (s : Finset (Fin 3)) :
    probability (fun y => Hi y ∧ atomSet k x y = s) = probability Hi * compLaw k x s := by
  set g : Ticket → Bool × Bool × Fin 255 :=
    fun y => (Event.turn y 44, Event.turn y 45, (Paths.splitRanks y.2).2) with hg
  have e1 : probability (fun y => Hi y ∧ atomSet k x y = s) =
      probability (fun y => Hi y ∧ compAtoms k x (g y) = s) := by
    refine prob_congr fun y => ?_
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rw [atomSet_eq, comp_end k x y (hon y h)] at h'
      exact h'
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rw [atomSet_eq, comp_end k x y (hon y h)]
      exact h'
  rw [e1, ← prob_partition Hi g (fun τ => compAtoms k x τ = s)]
  have e2 : ∀ τ : Bool × Bool × Fin 255,
      (if compAtoms k x τ = s then probability (fun y => Hi y ∧ g y = τ) else 0) =
        if compAtoms k x τ = s then probability Hi / 1020 else 0 := by
    intro τ
    by_cases h : compAtoms k x τ = s
    · rw [if_pos h, if_pos h]; exact hind τ
    · rw [if_neg h, if_neg h]
  simp only [e2]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold compLaw
  ring

#print axioms compLaw_sum
#print axioms comp_law
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
