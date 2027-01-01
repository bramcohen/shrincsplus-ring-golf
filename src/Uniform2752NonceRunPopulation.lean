import Uniform2752NonceRunGrid

/-! Both population rows at one physical projection. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open _root_.Alias29.Contest (extend)
variable {Ω : Type} {N : ℕ} {D : Finset Query}
    (B : Draw Ω K V N D) (ω : {o // B.usable o}) (i j : Half)
open _root_.Alias29.U2754.Images
open Physical
set_option exponentiation.threshold 2000
attribute [local irreducible] Bank.book
variable {C J W : Type} [Fintype Ω] [Fintype C] [Fintype J] [Fintype W]
    {A : C → Type} [∀ b, Fintype (A b)] [∀ b, Nonempty (A b)]
    {R : C → J → Type} [∀ b k, Fintype (R b k)]
    (a : ∀ b k, W ≃ A b × R b k) (F : ∀ b, J → Equiv.Perm (A b))
    (ψ : ∀ b, Tab D ≃ J × A b)
    (sd : C → BitVec 128) (cover : ∀ b l, request (sd b) l ∈ D) (r : C → RawTable)
    (idx : (Ω × Half × Half) ≃ C × J × W) (hb : Bank.book ⊆ D)
    (compute : ∀ p, C → (DeepDomain D → BitVec 256) → Zeros p)
    (trial : Ω × Half × Half → Trial K)

theorem runPopulation
    (grid : RunGrid B (fun z => (idx z).1) (destination a F ψ sd cover r idx) hb compute trial)
    (ε : ℚ) (size : (Fintype.card {o // ¬ B.usable o} : ℚ) = ε * Fintype.card Ω)
    (bad : Ω × Half × Half → Prop)
    (rep : ∀ p, C × Zeros p × Tab D → (Nonces p → BitVec 256) → Prop)
    (activity : ∀ p z, clearIssue trial p z →
      rep p (projection a F ψ sd cover r idx hb compute p z) (tuple a F ψ sd cover r idx hb compute p z))
    (rare : (∑ z, ind (bad z)) ≤ (Fintype.card (Ω × Half × Half) : ℚ) / 2^1500)
    (goodMap : ∀ p z, ¬ bad z →
      (∑ x, ind (rep p (projection a F ψ sd cover r idx hb compute p z) x)) ≤
        Fintype.card (Nonces p → BitVec 256) * (119808 * Short2755.Windows.floorQ : ℚ)) :
    let π := projection a F ψ sd cover r idx hb compute
    let Kc := places π (marked π (clearIssue trial))
    (∑ o, ∑ u, ∑ s, ind ((trial (o,u,s)).I)) ≤
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * (∑ o, ∑ u, ∑ s, Kc o u s) ∧
    119808 * (∑ o, ∑ u, ∑ s, Kc o u s) ≤
      (∑ o, ∑ u, ∑ s, drawStars B o u s) + 119808 * (∑ o, ∑ u, ∑ s, drawMids B o u s) +
      3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) := by
  constructor
  · have h := physicalIssue a F ψ sd cover r idx hb compute (clearIssue trial) bad
      (fun o u s => (trial (o,u,s)).I) rep (clearIssued trial) activity rare goodMap
    have eq : (Fintype.card Half : ℚ) = 2^128 := by rw [Fintype.card_fin]; norm_cast
    rw [eq] at h
    exact h
  · exact runCharge B (fun z => (idx z).1) (destination a F ψ sd cover r idx)
      hb compute trial grid ε size

#print axioms runPopulation
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
