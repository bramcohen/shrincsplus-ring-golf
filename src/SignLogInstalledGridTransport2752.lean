import SignLogInstalledGridColumn2752
import ReaderKernelMatch2752

/-! # Overlay-swap involution, `columnOfCounts`, and `prescribed_of_transport` (N4 / Risk #6)

Provides:
* `swapOverlay` and `overlay_swap_involutive`: exact involution `(h', z) ↦ (overlay A h' z, overlay A z h')`
  on `Tables D × Tables D` (`1.1.1.11.9`).
* `liveCount` and `columnOfCounts`: constructs `Sampling.ColumnLaw P coins original`
  from one-sided stability of `liveCount` under `overlay A`.
* `prescribed_of_transport` and `room_of_transport`: transports `P.prescribed` and `P.room`
  through any coin-preserving embedding `move : {e // live e} ↪ E` (`4.6`, `1.1.1.13.3.8.9`).
* `matchedRoom2752`: specialization to `matchedMove2752` (`ReaderKernelMatch2752`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 10000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Finset ShrincsGolf
open _root_.Alias29.U2752 (SignerLog)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open _root_.Uniform2752.Reader.Prep (Tags)
open Uniform2752.Reader.KernelMatch (rowBase oldEligible matchedMove2752 matchedMove2752_coin)
open scoped Classical BigOperators
noncomputable section

/-! ## 1. Joint overlay-swap involution (`swapOverlay`) -/

section OverlaySwap
variable {I V : Type}

/-- Joint swap involution `(h', z) ↦ (overlay A h' z, overlay A z h')`. -/
def swapOverlay (A : I → Prop) (p : (I → V) × (I → V)) : (I → V) × (I → V) :=
  (overlay A p.1 p.2, overlay A p.2 p.1)

theorem overlay_swap_involutive (A : I → Prop) : Function.Involutive (swapOverlay (V := V) A) := by
  rintro ⟨h, z⟩
  apply Prod.ext
  · funext i
    by_cases hi : A i <;> simp [swapOverlay, overlay, hi]
  · funext i
    by_cases hi : A i <;> simp [swapOverlay, overlay, hi]

theorem overlay_cancel_right (A : I → Prop) (w z : I → V) :
    overlay A (overlay A w z) w = w := by
  funext i
  by_cases hi : A i <;> simp [overlay, hi]

/-- Equivalence between `{(w, z) | overlay A w z = y}` and `I → V`, via `swapOverlay A`. -/
def overlayPreimageEquiv (A : I → Prop) (y : I → V) :
    {p : (I → V) × (I → V) // overlay A p.1 p.2 = y} ≃ (I → V) where
  toFun p := overlay A p.1.2 p.1.1
  invFun z' := ⟨(overlay A y z', overlay A z' y), by
    funext i
    by_cases hi : A i <;> simp [overlay, hi]⟩
  left_inv := by
    rintro ⟨⟨w, z⟩, hw⟩
    apply Subtype.ext
    have hinv := overlay_swap_involutive A (w, z)
    simp only [swapOverlay] at hinv
    rw [hw] at hinv
    exact hinv
  right_inv := by
    intro z'
    funext i
    by_cases hi : A i <;> simp [overlay, hi]

end OverlaySwap

/-! ## 2. `liveCount` and `columnOfCounts` (`ColumnLaw`) -/

section ColumnCounts
variable {E K V : Type} [Fintype E] {live : E → Prop} {D : Finset Query}
  (P : Template K V live) (coins : E → Coins)
  (original : E → Half → Half → Tables D)
  (physical : Half → Half → E → Tables D)

def liveCount (i j : Half) (c : Coins) (A : D → Prop) (y : Tables D) : ℕ :=
  Fintype.card {u : {e // live e} //
    coins u.val = c ∧ P.mask i j D u = A ∧ physical i j u.val = y}

/-- Build `ColumnLaw P coins original` from fixed-coordinate agreement, unfiltered row-law
equality, and one-sided `liveCount` stability under `overlay A`. -/
theorem columnOfCounts
    (fixed : ∀ i j (u : {e // live e}) q, ¬ P.mask i j D u q →
      physical i j u.val q = P.fixedTable i j D u q)
    (allRows : ∀ i j c (y : Tables D),
      Fintype.card {e : E // (coins e, physical i j e) = (c, y)} =
      Fintype.card {e : E // (coins e, original e i j) = (c, y)})
    (stable : ∀ i j c A y z, liveCount P coins physical i j c A y ≤
      liveCount P coins physical i j c A (overlay A y z)) :
    Nonempty (ColumnLaw P coins original) := by
  let sample : Half → Half → E → Tables D → Tables D := fun i j e z =>
    if h : live e then overlay (P.mask i j D ⟨e, h⟩) (P.fixedTable i j D ⟨e, h⟩) z
    else physical i j e
  refine ⟨⟨sample, fun i j u z => dif_pos u.property, fun i j c y => ?_⟩⟩
  have hstable_eq : ∀ (A : D → Prop) (w z : Tables D),
      liveCount P coins physical i j c A (overlay A w z) =
      liveCount P coins physical i j c A w := by
    intro A w z
    apply le_antisymm
    · have h2 := stable i j c A (overlay A w z) w
      rwa [overlay_cancel_right] at h2
    · exact stable i j c A w z
  have hoverlay_phys : ∀ (u : {e // live e}) (z : Tables D),
      overlay (P.mask i j D u) (P.fixedTable i j D u) z =
      overlay (P.mask i j D u) (physical i j u.val) z := by
    intro u z
    funext q
    by_cases hq : P.mask i j D u q
    · simp [overlay, hq]
    · simp [overlay, hq, fixed i j u q hq]
  -- Split LHS `{w : E × Tables D // (coins w.1, sample i j w.1 w.2) = (c, y)}` by `live w.1`
  have hsplitL :
      Fintype.card {w : E × Tables D // (coins w.1, sample i j w.1 w.2) = (c, y)} =
      Fintype.card {w : {e // live e} × Tables D //
        (coins w.1.val, overlay (P.mask i j D w.1) (physical i j w.1.val) w.2) = (c, y)} +
      Fintype.card {w : {e // ¬ live e} × Tables D //
        (coins w.1.val, physical i j w.1.val) = (c, y)} := by
    let eL : {w : E × Tables D // (coins w.1, sample i j w.1 w.2) = (c, y)} ≃
        {w : {e // live e} × Tables D //
          (coins w.1.val, overlay (P.mask i j D w.1) (physical i j w.1.val) w.2) = (c, y)} ⊕
        {w : {e // ¬ live e} × Tables D //
          (coins w.1.val, physical i j w.1.val) = (c, y)} :=
      { toFun := fun w =>
          if h : live w.1.1 then
            Sum.inl ⟨(⟨w.1.1, h⟩, w.1.2), by
              have hw := w.2
              simp only [sample, dif_pos h, hoverlay_phys] at hw
              exact hw⟩
          else
            Sum.inr ⟨(⟨w.1.1, h⟩, w.1.2), by
              have hw := w.2
              simp only [sample, dif_neg h] at hw
              exact hw⟩
        invFun := fun s =>
          match s with
          | Sum.inl u => ⟨(u.1.1.val, u.1.2), by
              simp only [sample, dif_pos u.1.1.property, hoverlay_phys]
              exact u.2⟩
          | Sum.inr u => ⟨(u.1.1.val, u.1.2), by
              simp only [sample, dif_neg u.1.1.property]
              exact u.2⟩
        left_inv := fun w => by
          apply Subtype.ext
          by_cases h : live w.1.1 <;> simp [h]
        right_inv := fun s => by
          rcases s with u | u
          · simp [u.1.1.property]
          · simp [u.1.1.property] }
    rw [Fintype.card_congr eL, Fintype.card_sum]
  -- Evaluate the dead branch
  have hdead :
      Fintype.card {w : {e // ¬ live e} × Tables D //
        (coins w.1.val, physical i j w.1.val) = (c, y)} =
      Fintype.card {e : {e // ¬ live e} // (coins e.val, physical i j e.val) = (c, y)} *
        Fintype.card (Tables D) := by
    let eD : {w : {e // ¬ live e} × Tables D // (coins w.1.val, physical i j w.1.val) = (c, y)} ≃
        {e : {e // ¬ live e} // (coins e.val, physical i j e.val) = (c, y)} × Tables D :=
      { toFun := fun w => (⟨w.1.1, w.2⟩, w.1.2)
        invFun := fun x => ⟨(x.1.1, x.2), x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eD, Fintype.card_prod]
  -- Evaluate the live branch by partitioning by `A := P.mask i j D u` and using `overlayPreimageEquiv`
  have hlive :
      Fintype.card {w : {e // live e} × Tables D //
        (coins w.1.val, overlay (P.mask i j D w.1) (physical i j w.1.val) w.2) = (c, y)} =
      Fintype.card {u : {e // live e} // (coins u.val, physical i j u.val) = (c, y)} *
        Fintype.card (Tables D) := by
    -- Fiber over `A : D → Prop` and `z' : Tables D` via `overlayPreimageEquiv A y`
    let eLive :
        {w : {e // live e} × Tables D //
          (coins w.1.val, overlay (P.mask i j D w.1) (physical i j w.1.val) w.2) = (c, y)} ≃
        Σ (A : D → Prop) (z' : Tables D),
          {u : {e // live e} //
            coins u.val = c ∧ P.mask i j D u = A ∧
            physical i j u.val = overlay A y z'} :=
      { toFun := fun w =>
          let A := P.mask i j D w.1.1
          let z' := overlay A w.1.2 (physical i j w.1.1.val)
          ⟨A, z', ⟨w.1.1, congrArg Prod.fst w.2, rfl, by
            have hy : overlay A (physical i j w.1.1.val) w.1.2 = y := congrArg Prod.snd w.2
            have hinv := overlay_swap_involutive A (physical i j w.1.1.val, w.1.2)
            simp only [swapOverlay, hy] at hinv
            exact (congrArg Prod.fst hinv).symm⟩⟩
        invFun := fun s =>
          let A := s.1
          let z' := s.2.1
          let u := s.2.2
          ⟨(u.1, overlay A z' y), Prod.ext u.2.1 (by
            rw [u.2.2.1, u.2.2.2]
            funext q
            by_cases hq : A q <;> simp [overlay, hq])⟩
        left_inv := fun w => by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · have hy : overlay (P.mask i j D w.1.1) (physical i j w.1.1.val) w.1.2 = y :=
              congrArg Prod.snd w.2
            have hinv := overlay_swap_involutive (P.mask i j D w.1.1)
              (physical i j w.1.1.val, w.1.2)
            simp only [swapOverlay, hy] at hinv
            exact congrArg Prod.snd hinv
        right_inv := fun s => by
          rcases s with ⟨A, z', ⟨u, hc, hA, hp⟩⟩
          subst hA
          dsimp only
          have hz' : overlay (P.mask i j D u) (overlay (P.mask i j D u) z' y) (physical i j u.val) = z' := by
            rw [hp]
            funext q
            by_cases hq : P.mask i j D u q <;> simp [overlay, hq]
          refine Sigma.ext rfl (heq_of_eq (Sigma.ext hz' (heq_of_eq ?_)))
          · apply Subtype.ext
            rfl }
    rw [Fintype.card_congr eLive, Fintype.card_sigma]
    have hinner : ∀ A : D → Prop,
        Fintype.card (Σ z' : Tables D,
          {u : {e // live e} //
            coins u.val = c ∧ P.mask i j D u = A ∧ physical i j u.val = overlay A y z'}) =
        liveCount P coins physical i j c A y * Fintype.card (Tables D) := by
      intro A
      rw [Fintype.card_sigma]
      have hterm : ∀ z' : Tables D,
          Fintype.card {u : {e // live e} //
            coins u.val = c ∧ P.mask i j D u = A ∧ physical i j u.val = overlay A y z'} =
          liveCount P coins physical i j c A y := fun z' => hstable_eq A y z'
      simp_rw [hterm, sum_const, card_univ, smul_eq_mul, mul_comm]
    simp_rw [hinner, ← sum_mul]
    congr 1
    -- Sum of `liveCount` over `A : D → Prop` equals `card {u // (coins u, physical u) = (c, y)}`
    let eSum : (Σ A : D → Prop,
        {u : {e // live e} //
          coins u.val = c ∧ P.mask i j D u = A ∧ physical i j u.val = y}) ≃
        {u : {e // live e} // (coins u.val, physical i j u.val) = (c, y)} :=
      { toFun := fun s => ⟨s.2.1, Prod.ext s.2.2.1 s.2.2.2.2⟩
        invFun := fun u => ⟨P.mask i j D u.1, ⟨u.1, congrArg Prod.fst u.2, rfl, congrArg Prod.snd u.2⟩⟩
        left_inv := by
          rintro ⟨A, ⟨u, hc, rfl, hp⟩⟩
          rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_sigma, Fintype.card_congr eSum]
  -- Recombine live and dead branches and apply `allRows`
  have hsplitR :
      Fintype.card {e : E // (coins e, physical i j e) = (c, y)} =
      Fintype.card {u : {e // live e} // (coins u.val, physical i j u.val) = (c, y)} +
      Fintype.card {u : {e // ¬ live e} // (coins u.val, physical i j u.val) = (c, y)} := by
    let eR : {e : E // (coins e, physical i j e) = (c, y)} ≃
        {u : {e // live e} // (coins u.val, physical i j u.val) = (c, y)} ⊕
        {u : {e // ¬ live e} // (coins u.val, physical i j u.val) = (c, y)} :=
      { toFun := fun e =>
          if h : live e.1 then Sum.inl ⟨⟨e.1, h⟩, e.2⟩ else Sum.inr ⟨⟨e.1, h⟩, e.2⟩
        invFun := fun s =>
          match s with
          | Sum.inl u => ⟨u.1.val, u.2⟩
          | Sum.inr u => ⟨u.1.val, u.2⟩
        left_inv := fun e => by
          apply Subtype.ext
          by_cases h : live e.1 <;> simp [h]
        right_inv := fun s => by
          rcases s with u | u
          · simp [u.1.property]
          · simp [u.1.property] }
    rw [Fintype.card_congr eR, Fintype.card_sum]
  rw [hsplitL, hlive, hdead, ← Nat.add_mul, ← hsplitR, allRows i j c y]

end ColumnCounts

/-! ## 3. `prescribed_of_transport`, `room_of_transport`, and `matchedRoom2752` -/

section Transport
variable {E K V : Type} [Fintype E] {live : E → Prop} {D : Finset Query}
  (P : Template K V live) (coins : E → Coins)
  (original : E → Half → Half → Tables D)

/-- Transport `P.prescribed coins original` through any coin-preserving embedding
`move : {e // live e} ↪ E` and per-column auxiliary permutation `aux`. -/
theorem prescribed_of_transport
    (sample : Half → Half → E → Tables D → Tables D)
    (law : ∀ i j c (y : Tables D),
      Fintype.card {w : E × Tables D // (coins w.1, sample i j w.1 w.2) = (c, y)} =
        Fintype.card {e : E // (coins e, original e i j) = (c, y)} * Fintype.card (Tables D))
    (move : {e // live e} ↪ E)
    (coin : ∀ u, coins (move u) = coins u.val)
    (aux : Half → Half → {e // live e} → Equiv.Perm (Tables D))
    (placed : ∀ i j u z, sample i j (move u) (aux i j u z) =
      overlay (P.mask i j D u) (P.fixedTable i j D u) z) :
    P.prescribed coins original := by
  intro i j c y
  have count := cylinder_count (H := Unit) live coins (P.mask i j D) (P.fixedTable i j D) c y
  rw [Fintype.card_unit, Nat.mul_one] at count
  rw [← count, ← law i j c y]
  let X := {u : {w : E × Tables D × Unit // live w.1} //
    (coins u.val.1, overlay (P.mask i j D ⟨u.val.1, u.property⟩)
      (P.fixedTable i j D ⟨u.val.1, u.property⟩) u.val.2.1) = (c, y)}
  let Y := {w : E × Tables D // (coins w.1, sample i j w.1 w.2) = (c, y)}
  let f : X → Y := fun u =>
    let m : {e // live e} := ⟨u.val.val.1, u.val.property⟩
    ⟨(move m, aux i j m u.val.val.2.1),
      (Prod.ext (coin m) (placed i j m u.val.val.2.1)).trans u.property⟩
  apply Fintype.card_le_of_injective f
  intro a b h
  have eq := congrArg Subtype.val h
  have hm : (⟨a.val.val.1, a.val.property⟩ : {e // live e}) = ⟨b.val.val.1, b.val.property⟩ :=
    move.injective (congrArg Prod.fst eq)
  have h1 : a.val.val.1 = b.val.val.1 := congrArg Subtype.val hm
  have h2 : a.val.val.2.1 = b.val.val.2.1 := by
    have hsnd : aux i j ⟨a.val.val.1, a.val.property⟩ a.val.val.2.1 =
        aux i j ⟨b.val.val.1, b.val.property⟩ b.val.val.2.1 := congrArg Prod.snd eq
    rw [hm] at hsnd
    exact (aux i j ⟨b.val.val.1, b.val.property⟩).injective hsnd
  exact Subtype.ext (Subtype.ext (Prod.ext h1 (Prod.ext h2 (Subsingleton.elim _ _))))

theorem room_of_transport (n : ℕ)
    (sample : Half → Half → E → Tables D → Tables D)
    (law : ∀ i j c (y : Tables D),
      Fintype.card {w : E × Tables D // (coins w.1, sample i j w.1 w.2) = (c, y)} =
        Fintype.card {e : E // (coins e, original e i j) = (c, y)} * Fintype.card (Tables D))
    (move : {e // live e} ↪ E)
    (coin : ∀ u, coins (move u) = coins u.val)
    (aux : Half → Half → {e // live e} → Equiv.Perm (Tables D))
    (placed : ∀ i j u z, sample i j (move u) (aux i j u z) =
      overlay (P.mask i j D u) (P.fixedTable i j D u) z) :
    P.room coins original n :=
  P.room_of_prescribed coins original n
    (prescribed_of_transport P coins original sample law move coin aux placed)

end Transport

/-- Specialization of `room_of_transport` to `matchedMove2752` (`ReaderKernelMatch2752`). -/
theorem matchedRoom2752
    {J Z K V : Type} [Fintype Z] [DecidableEq J]
    (F : J → Failures) (T : Tags J Z)
    (a : Adversary SignerLog.sub.sizes) (D : Finset Query)
    (R : Type) [Fintype R]
    (P : Template K V (eligible F T a D R))
    (original : Rows T a D R → Half → Half → Tables D)
    (n : ℕ)
    (fresh : Rows T a D R → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ fresh e = l})
    (sample : Half → Half → Rows T a D R → Tables D → Tables D)
    (law : ∀ i j c (y : Tables D),
      Fintype.card {w : Rows T a D R × Tables D // (coinAt T a D R w.1, sample i j w.1 w.2) = (c, y)} =
        Fintype.card {e : Rows T a D R // (coinAt T a D R e, original e i j) = (c, y)} *
          Fintype.card (Tables D))
    (aux : Half → Half → Member F T a D R → Equiv.Perm (Tables D))
    (placed : ∀ i j u z, sample i j (matchedMove2752 F T a D R fresh same u) (aux i j u z) =
      overlay (P.mask i j D u) (P.fixedTable i j D u) z) :
    P.room (coinAt T a D R) original n :=
  room_of_transport P (coinAt T a D R) original n sample law
    (matchedMove2752 F T a D R fresh same)
    (matchedMove2752_coin F T a D R fresh same)
    aux placed

#print axioms overlay_swap_involutive
#print axioms overlay_cancel_right
#print axioms columnOfCounts
#print axioms prescribed_of_transport
#print axioms room_of_transport
#print axioms matchedRoom2752

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
