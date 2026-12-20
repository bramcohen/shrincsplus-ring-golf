import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
The root kids are off the window (judeallred-f1).  DRAFT, type-checked only against a local stub of OrdChainCoord
(`Site := Fin 2049`, `cc z = -2 * z.val`; the proofs use `cc z` only as a value), not built in the chain.  No `sorry`.
Additive, new names.
Imports OrdChainCoord (`cc`) only.

The root-facing window of the next date is `c_k = r + 1022 + k`, `k = 1, …, 4` (`A_t = r_t + 1023 .. 1026`), and the root
kids sit at `r + 2, r + 4` (worst) or `r + 4, r + 6` (hill).  The differences between `{r + 2, r + 4, r + 6}` and the window
sites and their predecessors `{r + 1022, …, r + 1026}` are `1016 .. 1024`, never `0` mod `2049`, so:

* `rootKid_window_quiet` : every site `z` with `cc z ∈ {r + 2, r + 4, r + 6}` has `cc z ≠ c_k` and `cc z ≠ c_k - 1` for
  `k = 1, …, 4`, in the form of the root-kid part of the last conjunct of `Stage2` (OrdLineSliceK4).
* `rootKid_window_quiet_worst`, `rootKid_window_quiet_hill` : the same for the two shapes.

This is the root-kid half of `window_quiet`.  The kid half (sites of `kids S`) is held: it depends on whether the window is
tested against `S` or against `kids S`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-- Two chain values `r + a`, `r + b` differ when `a ≠ b`. -/
theorem add_ne_add_left' (r : ZMod 2049) {a b : ZMod 2049} (h : a ≠ b) : r + a ≠ r + b :=
  fun e => h (add_left_cancel e)

/-- The root kids at `r + 2`, `r + 4` or `r + 6` avoid the window `c_k = r + 1022 + k` and its predecessors. -/
theorem rootKid_window_quiet (rootKid : Finset Site) (r c1 c2 c3 c4 : ZMod 2049)
    (hc1 : c1 = r + 1023) (hc2 : c2 = r + 1024) (hc3 : c3 = r + 1025) (hc4 : c4 = r + 1026)
    (hroot : ∀ z ∈ rootKid, cc z = r + 2 ∨ cc z = r + 4 ∨ cc z = r + 6) :
    ∀ z ∈ rootKid, cc z ≠ c1 ∧ cc z ≠ c2 ∧ cc z ≠ c3 ∧ cc z ≠ c4 ∧
      cc z ≠ c1 - 1 ∧ cc z ≠ c2 - 1 ∧ cc z ≠ c3 - 1 ∧ cc z ≠ c4 - 1 := by
  intro z hz
  have e1 : c1 - 1 = r + 1022 := by rw [hc1]; ring
  have e2 : c2 - 1 = r + 1023 := by rw [hc2]; ring
  have e3 : c3 - 1 = r + 1024 := by rw [hc3]; ring
  have e4 : c4 - 1 = r + 1025 := by rw [hc4]; ring
  rw [e1, e2, e3, e4, hc1, hc2, hc3, hc4]
  rcases hroot z hz with h | h | h <;> rw [h] <;>
    exact ⟨add_ne_add_left' r (by decide), add_ne_add_left' r (by decide), add_ne_add_left' r (by decide),
      add_ne_add_left' r (by decide), add_ne_add_left' r (by decide), add_ne_add_left' r (by decide),
      add_ne_add_left' r (by decide), add_ne_add_left' r (by decide)⟩

/-- The worst shape: root kids at `r + 2`, `r + 4`, on the chain coordinates `cc`. -/
theorem rootKid_window_quiet_worst (rootKid : Finset Site) (r c1 c2 c3 c4 : ZMod 2049)
    (hc1 : c1 = r + 1023) (hc2 : c2 = r + 1024) (hc3 : c3 = r + 1025) (hc4 : c4 = r + 1026)
    (hroot : ∀ z ∈ rootKid, cc z = r + 2 ∨ cc z = r + 4) :
    ∀ z ∈ rootKid, cc z ≠ c1 ∧ cc z ≠ c2 ∧ cc z ≠ c3 ∧ cc z ≠ c4 ∧
      cc z ≠ c1 - 1 ∧ cc z ≠ c2 - 1 ∧ cc z ≠ c3 - 1 ∧ cc z ≠ c4 - 1 :=
  rootKid_window_quiet rootKid r c1 c2 c3 c4 hc1 hc2 hc3 hc4 fun z hz =>
    (hroot z hz).elim Or.inl fun h => Or.inr (Or.inl h)

/-- The hill shape: root kids at `r + 4`, `r + 6`, on the chain coordinates `cc`. -/
theorem rootKid_window_quiet_hill (rootKid : Finset Site) (r c1 c2 c3 c4 : ZMod 2049)
    (hc1 : c1 = r + 1023) (hc2 : c2 = r + 1024) (hc3 : c3 = r + 1025) (hc4 : c4 = r + 1026)
    (hroot : ∀ z ∈ rootKid, cc z = r + 4 ∨ cc z = r + 6) :
    ∀ z ∈ rootKid, cc z ≠ c1 ∧ cc z ≠ c2 ∧ cc z ≠ c3 ∧ cc z ≠ c4 ∧
      cc z ≠ c1 - 1 ∧ cc z ≠ c2 - 1 ∧ cc z ≠ c3 - 1 ∧ cc z ≠ c4 - 1 :=
  rootKid_window_quiet rootKid r c1 c2 c3 c4 hc1 hc2 hc3 hc4 fun z hz => Or.inr (hroot z hz)

#print axioms rootKid_window_quiet
#print axioms rootKid_window_quiet_worst
#print axioms rootKid_window_quiet_hill

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
