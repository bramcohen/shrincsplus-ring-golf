import Alias29ContactsPairStatus
import Alias29ContactsAdvance
import Alias29ContactsActual

/-! The incoming transition of a depth-4-pinned pending helper at a block `4 ≤ j < 11`
(A43 §3.2, item F4).

A helper set `S` is sparse at depth 4 (`Sparse p blank S 4 M`), its members share the site at
slot 4, and none of them is at the root's site at slot `4j`.  A subset `T` matches one ordinary
choice `r ≠ dark` at block `j`.  Then `T` is a paired history at block `j + 1` with mass
`M · startRate u j · copies / 16 · prepaid`.

* `offToll`: being off the root's site at `4j` makes the choice's toll 1.  For `plain` choices
  this is `current` with `incomingRuns`; a `muted` choice has the shape `visit i`, whose toll is 1.
* `pinnedSparse`: the destination pins the `n`-bit segment after slot 4 (`n = 4j + first − 4`,
  at least 12) into one fiber.  `fiberCap` and `ceilingPower` (t = 11) give `F ≤ 2^n / 2048`.  The
  toll bit inside `scale` divides by `2^(n+1)`, giving the factor `1/4096`.  This is
  `Reentry.backTransfer` with the release replaced by the depth-4 pin.
* `startQuarter`: `startCertified` gives `1/4096 ≤ startRate u j` for `3 ≤ j < 11`.
* `pinnedHistory`: `pinnedSparse`, then `startQuarter`, then `debit`.
* `pinned4Transfer`: the same on `Core k` with key `Prod.fst`, mass `2^40` and the pending status.
  This is the statement A43 §3.2 prints.

The note's `Pinned4` (CstDefsV2, not on main) is not imported.  `pinned4Transfer` takes the
three parts of it that the proof uses:
* `hsparse`: Pinned4's second conjunct;
* `hoff`: the off-center clause of its third;
* `hsame4`: the common site at slot 4.  The note's §3.2 remark proposes adding `hsame4` to
  `Pinned4`; it is not in the printed definition.

The hypotheses are jointly satisfiable: take `S = T` to be a single core that is off the root's
site at `4j` and matches `ch`.  A singleton is `Sparse … 4 (2^40)`, since `1 · 2^40 ≤ 2^40`, and
`hsame4` is trivial on a singleton. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 950000
set_option maxRecDepth 8000

variable {X : Type} (p : X → Path) {w : Path} {S T : Finset X} {M : ℚ} {u : ℕ}
  (key : X → Fin u)

/-- Off the root's site at slot `4b`, an ordinary choice pays toll 1. -/
theorem offToll {a : Path} {b : ℕ} {r : Choice} (m : Choice.Matches a w (4*b) r)
    (d : r.shape ≠ .dark) (off : a.site (4*b) ≠ w.site (4*b)) : r.shape.toll = 1 := by
  cases r with
  | plain t => exact incomingRuns d (fun c => off ((current w b m.1).1.mpr c))
  | muted i o x => rfl

/-- The depth-4 pin: `1/4096` of the sparse mass reaches block `b ≥ 4`. -/
theorem pinnedSparse {b : ℕ} {r : Choice} (hb4 : 4 ≤ b) (hb : b < 11)
    (old : Sparse p blank S 4 M) (sub : T ⊆ S)
    (same : ∀ x ∈ S, ∀ y ∈ S, (p x).site 4 = (p y).site 4)
    (ne : T.Nonempty) (h : r.shape.toll = 1)
    (models : ∀ x ∈ T, Choice.Matches (p x) w (4*b) r) :
    Sparse p blank T (4*b+r.shape.finalBit) (M * (1/4096 : ℚ) * (r.shape.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := Choice.valid (models x hx)
  have d : r.shape ≠ .dark := by intro eq;rw [eq] at h;contradiction
  have q := Run.span valid d
  let n := 4*b+r.shape.first-4
  have time : 4+n=4*b+r.shape.first := by unfold n;omega
  have big : 11 ≤ n := by unfold n;omega
  let z := r.site w (4*b)
  let F := fiber ((p x).site 4).val n z.val
  have m := sparseStep p (fun y => read (p y) 4 n) F old sub models
    (by omega) time (by omega) (by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have v := position (p y) 4 n
      rw [time,same y (sub hy) x (sub hx),(Choice.need (models y hy) h).2] at v
      exact v.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale valid d time (sparseNonneg p old) ?_ rfl
  have c := ceilingPower (n:=n) (t:=11) big le_rfl
  have k : F.card * 2^11 ≤ 2^n :=
    (Nat.mul_le_mul_right (2^11) (show F.card ≤ ceiling (2^n) from fiberCap ..)).trans c
  have k' : (F.card : ℚ) * 2^11 ≤ 2^n := by exact_mod_cast k
  rw [h,pow_succ]
  linarith

/-- `startCertified`: from block 3 on, the start rate is at least `1/4096`. -/
theorem startQuarter {b : ℕ} (hu : Width u) (hb3 : 3 ≤ b) (hb : b < 11) :
    (1/4096 : ℚ) ≤ startRate u b := by
  have c0 := startCertified hu ⟨b,hb⟩
  unfold startTest at c0
  have c := of_decide_eq_true c0
  have pos : (0:ℚ) < den u b := Nat.cast_pos.mpr c.1
  have e : den u b ≤ num u b * 4096 := c.2.1 hb3
  have e' : (den u b : ℚ) ≤ num u b * 4096 := by exact_mod_cast e
  unfold startRate
  rw [le_div_iff₀ pos]
  linarith

/-- The pinned pending helper becomes a paired history at block `b + 1`. -/
theorem pinnedHistory {b : ℕ} {r : Choice} {g : Status} {mark : Bool} (hu : Width u)
    (hb4 : 4 ≤ b) (hb : b < 11)
    (old : Sparse p blank S 4 M) (sub : T ⊆ S)
    (same : ∀ x ∈ S, ∀ y ∈ S, (p x).site 4 = (p y).site 4)
    (off : ∀ x ∈ S, (p x).site (4*b) ≠ w.site (4*b))
    (ne : T.Nonempty) (d : r.shape ≠ .dark)
    (models : ∀ x ∈ T, Choice.Matches (p x) w (4*b) r)
    (ok : Available r.radius (r.shape.finalBit-1) mark) :
    History p key w T (b+1)
      (M * (startRate u b * (r.shape.atom 1).copies/16) * prepaid r.radius mark)
      (g.after b r mark) := by
  obtain ⟨x,hx⟩ := ne
  have h := offToll (models x hx) d (off x (sub hx))
  have sp := pinnedSparse p hb4 hb old sub same ⟨x,hx⟩ h models
  have hM := sparseNonneg p old
  have hs := startQuarter hu (by omega) hb
  have sp' : Sparse p blank T (4*b+r.shape.finalBit)
      (M * (startRate u b * (r.shape.atom 1).copies/16)) := by
    refine sparseMono p sp (Finset.Subset.refl _) ?_
    have c : (0:ℚ) ≤ (r.shape.atom 1).copies := Nat.cast_nonneg _
    have t : M * (1/4096) ≤ M * startRate u b := mul_le_mul_of_nonneg_left hs hM
    calc M * (1/4096 : ℚ) * (r.shape.atom 1).copies/16
        ≤ M * startRate u b * (r.shape.atom 1).copies/16 := by gcongr
      _ = _ := by ring
  exact debit p key w T b _ (Choice.valid (models x hx)) d ok sp' models

/-- A43 §3.2 `pinned4Transfer`, with `Pinned4` replaced by the three parts of it the proof uses. -/
theorem pinned4Transfer (k : Fin 3) (z : Core k) {j : ℕ} (hj4 : 4 ≤ j) (hj11 : j < 11)
    {S T : Finset (Core k)}
    (hsparse : Sparse (routeOf k) blank S 4 ((2:ℚ)^40))
    (hoff : ∀ x ∈ S, (routeOf k x).site (4*j) ≠ (fromRoute (coreWord k z)).site (4*j))
    (hsame4 : ∀ x ∈ S, ∀ y ∈ S, (routeOf k x).site 4 = (routeOf k y).site 4)
    (hsub : T ⊆ S) (hne : T.Nonempty) {ch : Choice} (hd : ch.shape ≠ .dark)
    (hm : ∀ x ∈ T, Choice.Matches (routeOf k x) (fromRoute (coreWord k z)) (4*j) ch)
    {mark : Bool} (hok : Available ch.radius (ch.shape.finalBit - 1) mark) :
    History (routeOf k) Prod.fst (fromRoute (coreWord k z)) T (j+1)
      ((2:ℚ)^40 * (startRate (Event.width k) j * (ch.shape.atom 1).copies / 16 *
        prepaid ch.radius mark))
      (Status.after j ch mark .pending) := by
  have e : (2:ℚ)^40 * (startRate (Event.width k) j * (ch.shape.atom 1).copies / 16 *
      prepaid ch.radius mark) = (2:ℚ)^40 * (startRate (Event.width k) j *
      (ch.shape.atom 1).copies / 16) * prepaid ch.radius mark := by ring
  rw [e]
  exact pinnedHistory (routeOf k) Prod.fst (g := .pending) (widthOK k) hj4 hj11 hsparse hsub
    hsame4 hoff hne hd hm hok

#print axioms offToll
#print axioms pinnedSparse
#print axioms startQuarter
#print axioms pinnedHistory
#print axioms pinned4Transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
