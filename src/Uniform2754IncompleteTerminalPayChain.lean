import Uniform2754IncompleteTerminalChainBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
open _root_.Uniform2754.IncompleteEndFold (wordKernel payKernel)
variable {R : Roots} {a : ℕ} {rho : ℕ → ℚ≥0} {X : Type}

theorem chainBill40 (ok : Rates R) (ha : a ≤ 8) (cost : Enough rho)
    (bs : List Bool) (S U : Finset (Fin n)) (small : n ≤ 28)
    (hr : U.Nonempty → 2 ≤ U.card ∧ U.card ≤ 28)
    (A : Finset X) (K : X → Finset (Fin n)) (y : X → Entry n) (F : FoldState → ℚ≥0)
    (one : ∀ t ∈ A, K t ⊆ S)
    (two : ∀ t ∈ A, (y t).valid 40 bs 40 false (K t) (S \ K t) U)
    (inj : ∀ t ∈ A, ∀ z ∈ A, K t = K z → (y t).agrees (y z) → t = z) :
    let p := rates R a U.card 0
    ∑ t ∈ A, centerPrice (p 0) (K t) U * lastBill p 0 F (K t) (S \ K t) U (y t) ≤
      tailBill (payKernel 28 (p 0) (wordKernel (block rho p 0 true false) F)) ∅ S U := by
  intro p
  have nn (V : Finset (Fin n)) : 0 ≤ centerPrice (p 0) V U := by
    rw [centerPowers]
    positivity
  apply payBound (p 0) (wordKernel (block rho p 0 true false) F) S U small A _
    (fun _ _ => mul_nonneg (nn _) (lastNN ..)) (fun t V => K t = V)
    (fun t ht => ⟨_,one t ht,rfl⟩)
  intro V _ D sub same
  have data (t) (ht : t ∈ D) : (y t).valid 40 bs 40 false V (S \ V) U := by
    rw [←same t ht]
    exact two t (sub ht)
  have unique := fun t (ht : t ∈ D) z (hz : z ∈ D) =>
    inj t (sub ht) z (sub hz) ((same t ht).trans (same z hz).symm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (finalWord ok ha (by decide) le_rfl cost bs V (S \ V) U small disjoint_sdiff hr D y F
      data unique) (nn V))
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [same t ht]
  exact le_rfl

#print axioms chainBill40
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
