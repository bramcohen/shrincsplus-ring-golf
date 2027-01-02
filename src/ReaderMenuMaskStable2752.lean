import ReaderConcreteKernel2752
import SignLogInstalledGridTransport2752

/-! # `decode_kernel` fiber-shifted `liveCount` stability, `ColumnLaw`, and `SignedRow.Room` (K3 / Risk #6)

Provides:
* `liveCount_le_of_fiber_shift`: proves `liveCount Q_fresh coinAt physical i j c A y ≤ liveCount … (overlay A y z)`
  using `DecodedKernel.fiberEquiv` (`Trap D`) and free-coordinate identity `physical i j e q = e.2.2.1 q`
  on `A` (`L1`), avoiding any assumption that raw `Fin N` slots stay fixed across tables.
* `columnLaw_of_fiber_shift`: applies `N4` `columnOfCounts` to obtain `Nonempty (ColumnLaw Q_fresh coinAt original)`.
* `liftedRoom_of_columnLaw`: transports `ColumnLaw Q_fresh` along `liftedMove2752` (`K2`) via `N4`
  `room_of_transport`, yielding `P.room (coinAt …) original (Q - 6)` (`SignedRow.Room`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.MenuMaskStable
open Finset ShrincsGolf
open _root_.Alias29.U2752 (SignerLog)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open _root_.Uniform2752.Reader.Prep (Tags)
open Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open Uniform2752.Reader.ConcreteKernel
  (DecodedKernel liftedMove2752 liftedMove2752_coin)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (form packet U labels_eq)
open _root_.Alias29.Contest (extend)
open Uniform2752.Reader.QuarterShift (cellSwap deepZeros phiShift)
open scoped Classical BigOperators
noncomputable section

/-- Agreement away from the changed coordinates, transported through the common quarter shift. -/
theorem phiShift_agree_off
    (D : Finset Query) (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (h g : Tables D) (A : D → Prop)
    (packetAgree :
      let H := extend D ∅ (Uniform2752.Reader.PM.mask h)
      let G := extend D ∅ (Uniform2752.Reader.PM.mask g)
      ∀ l, form l ≠ .out → form l ≠ .seed →
        H (packet (U S H) l) = G (packet (U S H) l))
    (off : ∀ q, ¬ A q → h q = g q)
    (q : D) (hq : ¬ A (cellSwap book (deepZeros D S h) q)) :
    phiShift D book S h q = phiShift D book S g q := by
  have labels := labels_eq S
    (extend D ∅ (Uniform2752.Reader.PM.mask h))
    (extend D ∅ (Uniform2752.Reader.PM.mask g)) packetAgree
  have zeros : deepZeros D S h = deepZeros D S g := by
    funext p i
    unfold deepZeros
    rw [labels]
  unfold phiShift
  rw [← zeros]
  exact off _ hq

private theorem fiberEquiv_val_eq_of_eq
    {B_ker X_ker : Type} [Fintype B_ker] [Fintype X_ker]
    {D : Finset Query} {ker : B_ker → Tables D → X_ker → ℚ} (dk : DecodedKernel ker)
    {b₁ b₂ : B_ker} {h₁ h₂ h₁' h₂' : Tables D} {s : Fin dk.N}
    (hb : b₁ = b₂) (hh : h₁ = h₂) (hh' : h₁' = h₂')
    (heq₁ : ker b₁ h₁' (dk.dec b₁ h₁ s) = ker b₁ h₁ (dk.dec b₁ h₁ s))
    (heq₂ : ker b₂ h₂' (dk.dec b₂ h₂ s) = ker b₂ h₂ (dk.dec b₂ h₂ s)) :
    (dk.fiberEquiv b₁ h₁ h₁' (dk.dec b₁ h₁ s) heq₁ ⟨s, rfl⟩).1 =
    (dk.fiberEquiv b₂ h₂ h₂' (dk.dec b₂ h₂ s) heq₂ ⟨s, rfl⟩).1 := by
  subst hb; subst hh; subst hh'; rfl

private theorem fiberEquiv_val_injective
    {B_ker X_ker : Type} [Fintype B_ker] [Fintype X_ker]
    {D : Finset Query} {ker : B_ker → Tables D → X_ker → ℚ} (dk : DecodedKernel ker)
    (b : B_ker) (h h' : Tables D) (s₁ s₂ : Fin dk.N)
    (heq₁ : ker b h' (dk.dec b h s₁) = ker b h (dk.dec b h s₁))
    (heq₂ : ker b h' (dk.dec b h s₂) = ker b h (dk.dec b h s₂))
    (hs' : (dk.fiberEquiv b h h' (dk.dec b h s₁) heq₁ ⟨s₁, rfl⟩).1 =
           (dk.fiberEquiv b h h' (dk.dec b h s₂) heq₂ ⟨s₂, rfl⟩).1) :
    s₁ = s₂ := by
  have hp₁ := (dk.fiberEquiv b h h' (dk.dec b h s₁) heq₁ ⟨s₁, rfl⟩).2
  have hp₂ := (dk.fiberEquiv b h h' (dk.dec b h s₂) heq₂ ⟨s₂, rfl⟩).2
  have hx : dk.dec b h s₂ = dk.dec b h s₁ := by rw [← hp₂, ← hs', hp₁]
  have hcast : ∀ (x : X_ker) (hx' : dk.dec b h s₂ = x) (heq : ker b h' x = ker b h x),
      (dk.fiberEquiv b h h' x heq ⟨s₂, hx'⟩).1 =
      (dk.fiberEquiv b h h' (dk.dec b h s₂) heq₂ ⟨s₂, rfl⟩).1 := by
    intro x hx' heq
    cases hx'
    rfl
  have hsub :
      dk.fiberEquiv b h h' (dk.dec b h s₁) heq₁ ⟨s₁, rfl⟩ =
      dk.fiberEquiv b h h' (dk.dec b h s₁) heq₁ ⟨s₂, hx⟩ := by
    apply Subtype.ext
    rw [hcast (dk.dec b h s₁) hx heq₁]
    exact hs'
  exact congrArg Subtype.val ((dk.fiberEquiv b h h' (dk.dec b h s₁) heq₁).injective hsub)

section FiberStability
variable {J Z K V B_ker X_ker : Type} [Fintype Z] [DecidableEq J]
  [Fintype B_ker] [Fintype X_ker]
  (F : J → Failures) (T : Tags J Z)
  (a : Adversary SignerLog.sub.sizes) (D : Finset Query) (Q : ℕ)
  {ker : B_ker → Tables D → X_ker → ℚ} (dk : DecodedKernel ker)
  (projBase : Rows T a D (Tp (min 4 (Q - 2)) × Fin dk.N) → B_ker)
  (live_fresh : Rows T a D (Tp (min 4 (Q - 2)) × Fin dk.N) → Prop)
  (Q_fresh : Template K V live_fresh)
  (physical : Half → Half → Rows T a D (Tp (min 4 (Q - 2)) × Fin dk.N) → Tables D)

/-- Update `(table, slot)` of a row in `Rows T a D (Tp (min 4 (Q - 2)) × Fin dk.N)` while
keeping ticket, raw-table ticket, coin ticket, and reserved prefix fixed. -/
def replaceTableSlot (e : Rows T a D (Tp (min 4 (Q - 2)) × Fin dk.N))
    (h' : Tables D) (s' : Fin dk.N) : Rows T a D (Tp (min 4 (Q - 2)) × Fin dk.N) :=
  (e.1, e.2.1, h', e.2.2.2.1, (e.2.2.2.2.1, s'))

/-- **K3 (`liveCount` stability via `DecodedKernel.fiberEquiv`, Trap D):**
given that `projBase` depends only on `(raw_ticket, coin_ticket)`, replacing `h` by
`h' := overlay A h z` preserves `ker (projBase e) _ x`, maps `(h, s)` via `dk.fiberEquiv`
to a live row `e'` with identical mask `A` and `physical i j e' = overlay A y z`, and
`physical i j e` agrees with `e.2.2.1` on `A` (`L1`), `liveCount` is nondecreasing under
`y ↦ overlay A y z`. -/
theorem liveCount_le_of_fiber_shift
    (projBase_indep : ∀ e₁ e₂, e₁.2.1 = e₂.2.1 → e₁.2.2.2.1 = e₂.2.2.2.1 →
      projBase e₁ = projBase e₂)
    (i j : Half) (c : Coins) (A : D → Prop) (y z : Tables D)
    (phys_on_A : ∀ (v : {e // live_fresh e}),
      coinAt T a D _ v.val = c → Q_fresh.mask i j D v = A → physical i j v.val = y →
      ∀ q, A q → physical i j v.val q = v.val.2.2.1 q)
    (ker_same : ∀ (v : {e // live_fresh e}),
      coinAt T a D _ v.val = c → Q_fresh.mask i j D v = A → physical i j v.val = y →
      let b := projBase v.val
      let h := v.val.2.2.1
      let s := v.val.2.2.2.2.2
      ker b (overlay A h z) (dk.dec b h s) = ker b h (dk.dec b h s))
    (shifted_live : ∀ (v : {e // live_fresh e})
      (hc : coinAt T a D _ v.val = c) (hA : Q_fresh.mask i j D v = A) (hy : physical i j v.val = y),
      let b := projBase v.val
      let h := v.val.2.2.1
      let s := v.val.2.2.2.2.2
      let s' := (dk.fiberEquiv b h (overlay A h z) (dk.dec b h s)
        (ker_same v hc hA hy) ⟨s, rfl⟩).1
      let e' := replaceTableSlot T a D Q dk v.val (overlay A h z) s'
      ∃ (hl' : live_fresh e'),
        Q_fresh.mask i j D ⟨e', hl'⟩ = A ∧
        physical i j e' = overlay A y z) :
    liveCount Q_fresh (coinAt T a D _) physical i j c A y ≤
      liveCount Q_fresh (coinAt T a D _) physical i j c A (overlay A y z) := by
  let S₁ := {v : {e // live_fresh e} //
    coinAt T a D _ v.val = c ∧ Q_fresh.mask i j D v = A ∧ physical i j v.val = y}
  let S₂ := {v : {e // live_fresh e} //
    coinAt T a D _ v.val = c ∧ Q_fresh.mask i j D v = A ∧ physical i j v.val = overlay A y z}
  let f : S₁ → S₂ := fun v =>
    let b := projBase v.1.val
    let h := v.1.val.2.2.1
    let s := v.1.val.2.2.2.2.2
    let s' := (dk.fiberEquiv b h (overlay A h z) (dk.dec b h s)
      (ker_same v.1 v.2.1 v.2.2.1 v.2.2.2) ⟨s, rfl⟩).1
    let e' := replaceTableSlot T a D Q dk v.1.val (overlay A h z) s'
    let hsh := shifted_live v.1 v.2.1 v.2.2.1 v.2.2.2
    ⟨⟨e', hsh.choose⟩, v.2.1, hsh.choose_spec.1, hsh.choose_spec.2⟩
  apply Fintype.card_le_of_injective f
  intro v₁ v₂ hfeq
  have he' : (f v₁).1.val = (f v₂).1.val := congrArg (fun u => u.1.val) hfeq
  have h1 : v₁.1.val.1 = v₂.1.val.1 := congrArg Prod.fst he'
  have h21 : v₁.1.val.2.1 = v₂.1.val.2.1 := congrArg (fun e => e.2.1) he'
  have h2221 : v₁.1.val.2.2.2.1 = v₂.1.val.2.2.2.1 := congrArg (fun e => e.2.2.2.1) he'
  have hpref : v₁.1.val.2.2.2.2.1 = v₂.1.val.2.2.2.2.1 := congrArg (fun e => e.2.2.2.2.1) he'
  have hov : overlay A v₁.1.val.2.2.1 z = overlay A v₂.1.val.2.2.1 z :=
    congrArg (fun e => e.2.2.1) he'
  have htab : v₁.1.val.2.2.1 = v₂.1.val.2.2.1 := by
    funext q
    by_cases hq : A q
    · have hp1 := phys_on_A v₁.1 v₁.2.1 v₁.2.2.1 v₁.2.2.2 q hq
      have hp2 := phys_on_A v₂.1 v₂.2.1 v₂.2.2.1 v₂.2.2.2 q hq
      rw [← hp1, ← hp2, v₁.2.2.2, v₂.2.2.2]
    · have hq' := congrFun hov q
      simpa [overlay, hq] using hq'
  have hb : projBase v₁.1.val = projBase v₂.1.val :=
    projBase_indep v₁.1.val v₂.1.val h21 h2221
  have hs' : (f v₁).1.val.2.2.2.2.2 = (f v₂).1.val.2.2.2.2.2 :=
    congrArg (fun e => e.2.2.2.2.2) he'
  have heq₂' :
      ker (projBase v₁.1.val) (overlay A v₁.1.val.2.2.1 z)
          (dk.dec (projBase v₁.1.val) v₁.1.val.2.2.1 v₂.1.val.2.2.2.2.2) =
      ker (projBase v₁.1.val) v₁.1.val.2.2.1
          (dk.dec (projBase v₁.1.val) v₁.1.val.2.2.1 v₂.1.val.2.2.2.2.2) := by
    rw [hb, htab]
    exact ker_same v₂.1 v₂.2.1 v₂.2.2.1 v₂.2.2.2
  have hs'_same :
      (dk.fiberEquiv (projBase v₁.1.val) v₁.1.val.2.2.1 (overlay A v₁.1.val.2.2.1 z)
        (dk.dec (projBase v₁.1.val) v₁.1.val.2.2.1 v₁.1.val.2.2.2.2.2)
        (ker_same v₁.1 v₁.2.1 v₁.2.2.1 v₁.2.2.2) ⟨v₁.1.val.2.2.2.2.2, rfl⟩).1 =
      (dk.fiberEquiv (projBase v₁.1.val) v₁.1.val.2.2.1 (overlay A v₁.1.val.2.2.1 z)
        (dk.dec (projBase v₁.1.val) v₁.1.val.2.2.1 v₂.1.val.2.2.2.2.2)
        heq₂' ⟨v₂.1.val.2.2.2.2.2, rfl⟩).1 := by
    refine hs'.trans (fiberEquiv_val_eq_of_eq dk hb.symm htab.symm
      (congrArg (fun t => overlay A t z) htab.symm)
      (ker_same v₂.1 v₂.2.1 v₂.2.2.1 v₂.2.2.2) heq₂')
  have hs : v₁.1.val.2.2.2.2.2 = v₂.1.val.2.2.2.2.2 :=
    fiberEquiv_val_injective dk (projBase v₁.1.val) v₁.1.val.2.2.1 (overlay A v₁.1.val.2.2.1 z)
      v₁.1.val.2.2.2.2.2 v₂.1.val.2.2.2.2.2
      (ker_same v₁.1 v₁.2.1 v₁.2.2.1 v₁.2.2.2) heq₂' hs'_same
  exact Subtype.ext (Subtype.ext
    (Prod.ext h1 (Prod.ext h21 (Prod.ext htab (Prod.ext h2221 (Prod.ext hpref hs))))))

/-- **K3 (`ColumnLaw` via `N4` `columnOfCounts` and `liveCount_le_of_fiber_shift`).** -/
theorem columnLaw_of_fiber_shift
    (original : Rows T a D (Tp (min 4 (Q - 2)) × Fin dk.N) → Half → Half → Tables D)
    (projBase_indep : ∀ e₁ e₂, e₁.2.1 = e₂.2.1 → e₁.2.2.2.1 = e₂.2.2.2.1 →
      projBase e₁ = projBase e₂)
    (fixed : ∀ i j (u : {e // live_fresh e}) q, ¬ Q_fresh.mask i j D u q →
      physical i j u.val q = Q_fresh.fixedTable i j D u q)
    (allRows : ∀ i j c (y : Tables D),
      Fintype.card {e : Rows T a D (Tp (min 4 (Q - 2)) × Fin dk.N) //
        (coinAt T a D _ e, physical i j e) = (c, y)} =
      Fintype.card {e : Rows T a D (Tp (min 4 (Q - 2)) × Fin dk.N) //
        (coinAt T a D _ e, original e i j) = (c, y)})
    (phys_on_A : ∀ i j c A y (v : {e // live_fresh e}),
      coinAt T a D _ v.val = c → Q_fresh.mask i j D v = A → physical i j v.val = y →
      ∀ q, A q → physical i j v.val q = v.val.2.2.1 q)
    (ker_same : ∀ i j c A y z (v : {e // live_fresh e}),
      coinAt T a D _ v.val = c → Q_fresh.mask i j D v = A → physical i j v.val = y →
      let b := projBase v.val
      let h := v.val.2.2.1
      let s := v.val.2.2.2.2.2
      ker b (overlay A h z) (dk.dec b h s) = ker b h (dk.dec b h s))
    (shifted_live : ∀ i j c A y z (v : {e // live_fresh e})
      (hc : coinAt T a D _ v.val = c) (hA : Q_fresh.mask i j D v = A) (hy : physical i j v.val = y),
      let b := projBase v.val
      let h := v.val.2.2.1
      let s := v.val.2.2.2.2.2
      let s' := (dk.fiberEquiv b h (overlay A h z) (dk.dec b h s)
        (ker_same i j c A y z v hc hA hy) ⟨s, rfl⟩).1
      let e' := replaceTableSlot T a D Q dk v.val (overlay A h z) s'
      ∃ (hl' : live_fresh e'),
        Q_fresh.mask i j D ⟨e', hl'⟩ = A ∧
        physical i j e' = overlay A y z) :
    Nonempty (ColumnLaw Q_fresh (coinAt T a D _) original) :=
  columnOfCounts Q_fresh (coinAt T a D _) original physical fixed allRows
    (fun i j c A y z =>
      liveCount_le_of_fiber_shift T a D Q dk projBase live_fresh Q_fresh physical
        projBase_indep i j c A y z
        (phys_on_A i j c A y) (ker_same i j c A y z) (shifted_live i j c A y z))

/-- **K3 (`SignedRow.Room` transport along `liftedMove2752`):**
transports `ColumnLaw Q_fresh` onto any `Template` `P` on `eligible F T a D (Tp (min 4 (Q - 2)) × Fin dk.N)`
whose `mask` and `fixedTable` agree with `Q_fresh ∘ liftedMove2752`. -/
theorem liftedRoom_of_columnLaw
    (original : Rows T a D (Tp (min 4 (Q - 2)) × Fin dk.N) → Half → Half → Tables D)
    (fresh' : Rows T a D (Fin dk.N) → Bool)
    (same' : ∀ b l,
      Fintype.card {e : Rows T a D (Fin dk.N) //
        rowBase T a D (Fin dk.N) e = b ∧ oldEligible F T a D (Fin dk.N) e = l} =
      Fintype.card {e : Rows T a D (Fin dk.N) //
        rowBase T a D (Fin dk.N) e = b ∧ fresh' e = l})
    (L : ColumnLaw Q_fresh (coinAt T a D _) original)
    (P : Template K V (eligible F T a D (Tp (min 4 (Q - 2)) × Fin dk.N)))
    (hlive : ∀ u : Member F T a D (Tp (min 4 (Q - 2)) × Fin dk.N),
      live_fresh (liftedMove2752 F T a D Q (Fin dk.N) fresh' same' u))
    (hmask : ∀ i j (u : Member F T a D (Tp (min 4 (Q - 2)) × Fin dk.N)),
      Q_fresh.mask i j D ⟨liftedMove2752 F T a D Q (Fin dk.N) fresh' same' u, hlive u⟩ =
      P.mask i j D u)
    (hfix : ∀ i j (u : Member F T a D (Tp (min 4 (Q - 2)) × Fin dk.N)),
      Q_fresh.fixedTable i j D ⟨liftedMove2752 F T a D Q (Fin dk.N) fresh' same' u, hlive u⟩ =
      P.fixedTable i j D u) :
    P.room (coinAt T a D (Tp (min 4 (Q - 2)) × Fin dk.N)) original (Q - 6) :=
  room_of_transport P (coinAt T a D _) original (Q - 6) L.sample L.law
    (liftedMove2752 F T a D Q (Fin dk.N) fresh' same')
    (liftedMove2752_coin F T a D Q (Fin dk.N) fresh' same')
    (fun _ _ _ => Equiv.refl _)
    (fun i j u z => by
      simpa [hmask i j u, hfix i j u] using
        L.live_eq i j ⟨liftedMove2752 F T a D Q (Fin dk.N) fresh' same' u, hlive u⟩ z)

end FiberStability

#print axioms phiShift_agree_off
#print axioms liveCount_le_of_fiber_shift
#print axioms columnLaw_of_fiber_shift
#print axioms liftedRoom_of_columnLaw

end
end Uniform2752.Reader.MenuMaskStable
