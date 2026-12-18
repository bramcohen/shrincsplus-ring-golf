import Uniform2754HighEndpointClassEightReview
/-!
The moment-row obligation of the projected route, one Prop per cell (danieljperry-c1).

After `ClassEightReview`, `ProjectedSound` at a projected span-11 cell (dates `j ≤ 34`, loads
`n = e+1 ≤ 77`, any class 0..8) needs only a moment row.  It splits in two:

* `MassBound k n j Mt` (**not decidable data**): a prefix cover of `prior k j` by populations
  (`s`, `v`, `cover`, exactly the hypotheses `priceOn` takes) whose prefix mass
  `unitCap k · avg_x Σ_a P(history) · orderedCost(unit, d)` is at most the published row
  `Mt d` on `d ≤ n`.  This is the probability side, the same statement `priceOn`'s `upper`
  makes (there with `price = 2 · mass`).
* `RowFits` (**decidable data**, CH28 pattern): `cellWeight k e j · Mt d ≤ T · M_review d`,
  together with `0 ≤ Mt d`, on `d ≤ e+1`, a finite check over rationals once `Mt`, `T`, `M_review`
  are tables.

`projectedSound_of_rows`: both, at every projected cell, give `ProjectedSound`.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical
namespace Link

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill
open scoped Classical
noncomputable section

/-- **The probability side** at width `k`, load `n`, date `j`, against a published row `Mt`. -/
def MassBound (k : Fin 3) (n j : ℕ) (Mt : ℕ → ℚ) : Prop :=
  ∃ (I : Type) (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x),
    (∀ x b, LateCount.Full.prior k j x b → ∃ a ∈ s x, history (v x a).H b) ∧
    (∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).mass d) ≤ Mt d)

/-- **The data side** at one cell: the published row, weighted, fits under the review's row. -/
def RowFits (k : Fin 3) (e j : ℕ) (Mt : ℕ → ℚ) (T : ℚ) (Mr : ℕ → ℚ) : Prop :=
  ∀ d ≤ e+1, 0 ≤ Mt d ∧ cellWeight k e j * Mt d ≤ T * Mr d

instance (k : Fin 3) (e j : ℕ) (Mt : ℕ → ℚ) (T : ℚ) (Mr : ℕ → ℚ) :
    Decidable (RowFits k e j Mt T Mr) := by
  unfold RowFits; infer_instance

theorem cellWeight_nonneg (k : Fin 3) (e j : ℕ) : 0 ≤ cellWeight k e j := by
  unfold cellWeight
  split_ifs <;> exact weightBy_nonneg _ _ _

/-- **One cell.** -/
theorem cellSound (k : Fin 3) (e j : ℕ) (m : Fin 9) (hn : e + 1 ≤ 77) (hj : j ≤ 34)
    (Mt : ℕ → ℚ) (T : ℚ) (Mr : ℕ → ℚ)
    (mass : MassBound k (e+1) j Mt) (fits : RowFits k e j Mt T Mr) :
    cellWeight k e j * physCost k (e+1) j m ≤ reviewProjected T Mr (e+1) j (m.val + 3) := by
  obtain ⟨I, s, v, cover, upper⟩ := mass
  have c := classReviewCell m hn hj s v cover Mt upper (fun d hd => (fits d hd).1)
  exact (mul_le_mul_of_nonneg_left c (cellWeight_nonneg k e j)).trans
    (reviewScale _ T Mt Mr _ (fun d hd => (fits d hd).2))

/-- **ProjectedSound from the rows.**  `Mt` is the published prefix-mass row per width, load
and date. -/
theorem projectedSound_of_rows (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ) (Mt : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (range : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → e + 1 ≤ 77 ∧ j ≤ 34)
    (mass : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → MassBound k (e+1) j (Mt k (e+1) j))
    (fits : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m →
      RowFits k e j (Mt k (e+1) j) (T k (e+1) j) (M k (e+1) j)) :
    ProjectedSound proj T M := by
  intro k e j m hc hp
  have r := range k e j m hc hp
  exact cellSound k e j m r.1 r.2 _ _ _ (mass k e j m hc hp) (fits k e j m hc hp)

#print axioms cellWeight_nonneg
#print axioms cellSound
#print axioms projectedSound_of_rows
end
end Link
end Forest.Physical
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
