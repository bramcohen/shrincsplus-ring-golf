import Uniform2754IncompleteTerminalRowCover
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
variable {R : Roots} {B a w q : ℕ} {rho : ℕ → ℚ≥0} {X : Type}

theorem rowFold (ok : Rates R) (ha : a ≤ 8) (lo : 36 ≤ B) (hw : B ≤ w)
    (stop : w+4 ≤ 44) (cost : Enough rho) (bs : List Bool) (M : ℕ)
    (s u : Finset (Fin n)) (hr : 0 < (s ∩ u).card → 2 ≤ q ∧ q ≤ 28)
    (E : X → Shape n) (A : Finset X)
    (inj : ∀ x ∈ A, ∀ y ∈ A, (∀ i ∈ s, (E x).2 i = (E y).2 i) → x = y)
    (cov : ∀ x ∈ A, coveredRows B bs w u (E x) (failedSlots M) s) :
    ∑ x ∈ A, rowFee (rates R a q 0) s u (E x) ≤
      factor s.card (s ∩ u).card *
        (_root_.Uniform2754.IncompleteEndFold.repair rho (rates R a q 0) 28 (w-B) M
          s.card (s ∩ u).card : ℚ) :=
  (rowBound _ B bs w u E _ s A inj cov).trans ((namedRowsLe ..).trans
    (mul_le_mul_of_nonneg_left (repairLe ok ha hr lo hw stop cost bs M s.card) (factorNN ..)))

#print axioms rowFold
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
