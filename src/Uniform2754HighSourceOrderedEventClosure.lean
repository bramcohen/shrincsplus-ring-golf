import Uniform2754HighSourceOrderedEventCell
/-!
The class closure leaf in reference-date form (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

Geometry (Uniform2754HighSourceOrderedDeparted.md, sections 1 and "Pinned helpers"): measured from a reference date `ref`
a helper that left the target's site (departed), or sits at a pin of a cone node, cannot Direct-resolve, be on the target's site, or be pinned
before `ref + 11`:
* departed companion, `Visited` pin of day `d`: `ref = d`; first resolve `d + 11`, first return `d + 12`;
* `Sent` pin of day `d`: `ref = d - 1`; first resolve `d + 10`, first return `d + 11`.

* `Inert` : the reference-date form of the leaf (no resolve, no arrival, no pin, for the dates `ref + 1 .. ref + 10`).
* `ClosureLeaf` : the leaf for the end status `x` or `p l` of block `t0`: some reference date `t0 - 1 <= ref <= t0 + 3` makes the helper `Inert`.
* `inert_block` : consequence for block `t0 + 4`: the helper is inert for all four of its days (`BLeaf.departed / pinned_inert` shape for the next block).
* `inert_ten` : the dates of the block `t0 + 8` that are still inside the window (`ref + 10 >= t0 + 9`): block `t0 + 8` reaches date `t0 + 11`, so a departed helper is NOT inert there: the re-label `x -> b (released, tag ref)` is due at the boundary `t0 + 8`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

variable (k : Fin 3) (x : Ticket) (PS : Fin 4 → ℕ → Finset Site)

/-- Reference-date form: for the dates `t` with `ref < t <= ref + 10` the helper does not resolve day `t`, is not on the target's site at `t + 1`, and is not pinned at `t + 1`. -/
def Inert (y : Ticket) (ref : ℕ) : Prop :=
  ∀ t, ref < t → t ≤ ref + 10 →
    ¬ (resolves k x y t ∨ onS k x y (t + 1) ∨ (pinAt k PS y (t + 1)).isSome)

/-- The class closure leaf of one helper whose end status in block `t0` is `x` or `p l`. -/
def ClosureLeaf (t0 : ℕ) (y : Ticket) : Prop :=
  (stB k x t0 PS y 4 = St.x ∨ ∃ l, stB k x t0 PS y 4 = St.p l) →
    ∃ ref, t0 ≤ ref + 1 ∧ ref ≤ t0 + 3 ∧ Inert k x PS y ref

theorem inert_block {y : Ticket} {t0 ref : ℕ} (h1 : t0 ≤ ref + 1) (h2 : ref ≤ t0 + 3)
    (hI : Inert k x PS y ref) (d : ℕ) (hd : d < 4) :
    ¬ resolves k x y (t0 + 4 + d) ∧ ¬ onS k x y (t0 + 4 + (d + 1)) ∧
      pinAt k PS y (t0 + 4 + (d + 1)) = none := by
  have h := hI (t0 + 4 + d) (by omega) (by omega)
  have e : t0 + 4 + d + 1 = t0 + 4 + (d + 1) := by omega
  rw [e] at h
  have h' := not_or.mp h
  have h'' := not_or.mp h'.2
  refine ⟨h'.1, h''.1, ?_⟩
  rcases hp : pinAt k PS y (t0 + 4 + (d + 1)) with _ | v
  · rfl
  · exact (h''.2 (by rw [hp]; rfl)).elim

/-- A departed or pinned helper is no longer inert in block `t0 + 8`: only the dates up to `ref + 10` are covered. -/
theorem inert_second {y : Ticket} {t0 ref : ℕ} (h1 : t0 ≤ ref + 1) (h2 : ref ≤ t0 + 3)
    (hI : Inert k x PS y ref) (d : ℕ) (hd : d < 4) (hlt : t0 + 8 + d ≤ ref + 10) :
    ¬ resolves k x y (t0 + 8 + d) ∧ ¬ onS k x y (t0 + 8 + (d + 1)) ∧
      pinAt k PS y (t0 + 8 + (d + 1)) = none := by
  have h := hI (t0 + 8 + d) (by omega) hlt
  have e : t0 + 8 + d + 1 = t0 + 8 + (d + 1) := by omega
  rw [e] at h
  have h' := not_or.mp h
  have h'' := not_or.mp h'.2
  refine ⟨h'.1, h''.1, ?_⟩
  rcases hp : pinAt k PS y (t0 + 8 + (d + 1)) with _ | v
  · rfl
  · exact (h''.2 (by rw [hp]; rfl)).elim

#print axioms inert_block
#print axioms inert_second
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
