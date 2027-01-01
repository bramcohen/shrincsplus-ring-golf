import SignLogInstalledGridCarrier2752

/-! # Simultaneous common gate and usability record on `Template.expanded` (N6 / Risk #5)

Provides:
* `ticket_pos`: any ticket `t : Tickets T.p` has strictly positive leaf mass `0 < T.p t.1`.
* `member_mass_pos`: any `u : Member F T a D R` has `0 < T.toLeaves.mass (T.key u.val.1.1)`.
* `Template.usable_record`: on `Ω := P.space n` (`B := P.expanded n back`), every usable
  exterior `ω` simultaneously satisfies `0 < T.p u.val.1.1`, `usable (F k)`, `T.live k`,
  and common exterior `(Δ, fams, bg, tree, labels, suffix, fullGate)` across all columns
  `(i, j)` (`1.1.1.11.8`, `4.2`, `4.3`, `9.1.1.2`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Finset ShrincsGolf
open _root_.Alias29.U2752 (SignerLog)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Uniform2752.Reader.Prep (Tags Leaves)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key)
open scoped Classical BigOperators
noncomputable section

/-- Any ticket `t : Tickets w` for a nonnegative rational weight `w` has `0 < w t.1`. -/
theorem ticket_pos {X : Type} [Fintype X] (w : X → ℚ) (nn : ∀ x, 0 ≤ w x)
    (t : Tickets w) : 0 < w t.1 := by
  have hc : 0 < copies w t.1 := Fin.pos t.2
  have hcq : (0 : ℚ) < (copies w t.1 : ℚ) := by exact_mod_cast hc
  rw [copies_cast w nn t.1] at hcq
  have hscale : 0 < scale w := prod_pos fun x _ => (w x).den_pos
  have hscaleq : (0 : ℚ) ≤ (scale w : ℚ) := by exact_mod_cast hscale.le
  exact pos_of_mul_pos_left hcq hscaleq

/-- Any eligible member `u : Member F T a D R` has strictly positive key mass in `T.toLeaves`. -/
theorem member_mass_pos {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary SignerLog.sub.sizes} {D : Finset Query} {R : Type}
    (u : Member F T a D R) :
    0 < T.toLeaves.mass (T.key u.val.1.1) := by
  have hp : 0 < T.p u.val.1.1 := ticket_pos T.p T.p_nn u.val.1
  have hmem : u.val.1.1 ∈ univ.filter (fun z => T.key z = T.key u.val.1.1) :=
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  exact hp.trans_le (single_le_sum (fun z _ => T.p_nn z) hmem)

/-- Simultaneous common gate and usability record on `P.expanded n back` (`1.1.1.11.8`, `4.2`,
`4.3`, `9.1.1.2`): every usable exterior `ω` carries positive leaf weight, `usable (F k)`,
`T.live k`, and identical exterior `(Δ, fams, bg, tree, labels, suffix)` across all columns
`(i, j)` with `B.gate ω i j = fullGate (P.gate u i j) (swapCells …).2`. -/
theorem Template.usable_record
    {J Z K V : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary SignerLog.sub.sizes} {D : Finset Query}
    {R : Type} [Fintype R] (P : Template K V (eligible F T a D R))
    (n : ℕ) (back : LocalPool (Rows T a D R) D n → Half → Half → Tables D)
    (full : ∀ k, usable (F k) → 0 < T.toLeaves.mass k → T.live k)
    (ω : {w // (P.expanded n back).usable w}) :
    let B := P.expanded n back
    let t := (P.link n).symm ω
    let u := t.1
    let k := T.key u.val.1.1
    0 < T.p u.val.1.1 ∧ usable (F k) ∧ T.live k ∧
    B.layer ω = P.layer u ∧ B.tree ω = P.tree u ∧
    B.labels ω = P.labels u ∧ B.suffix ω = t.2.2.2 ∧
    (∀ i j, (B.gate ω i j).Δ = B.layer ω ∧
      (B.gate ω i j).sk = key i j ∧
      (B.gate ω i j).fams = (P.gate u i j).fams ∧
      (B.gate ω i j).bg = (P.gate u i j).bg ∧
      B.gate ω i j = fullGate (P.gate u i j)
        (swapCells t.2.1 (P.decode i j u t.2.2.1).2).2) := by
  dsimp only
  let u := ((P.link n).symm ω).1
  have hp : 0 < T.p u.val.1.1 := ticket_pos T.p T.p_nn u.val.1
  have hu : usable (F (T.key u.val.1.1)) := u.property
  have hlive : T.live (T.key u.val.1.1) := full _ hu (member_mass_pos u)
  refine ⟨hp, hu, hlive, rfl, rfl, rfl, rfl, fun i j => ?_⟩
  exact ⟨(P.expanded n back).hd ω i j, (P.expanded n back).hk ω i j, rfl, rfl, rfl⟩

#print axioms ticket_pos
#print axioms member_mass_pos
#print axioms Template.usable_record

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
