import Uniform2754IncompleteTerminalRunFamily
import Uniform2754IncompleteTerminalFold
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
open _root_.Uniform2754.IncompleteLaw (spec32)
open _root_.Uniform2754.IncompleteEndFold (tableOf)
variable {R : Roots} {B a w : ℕ} {rho : ℕ → ℚ≥0} {X : Type}

theorem stageFamily (ok : Rates R) (ha : a ≤ 8) (lo : 36 ≤ B) (hw : B ≤ w)
    (stop : w+4 ≤ 44) (cost : Enough rho) (bs : List Bool) (paid guard : Bool)
    (K S U V H : Finset (Fin n)) (dis : Disjoint K V) (hr : U.Nonempty → 2 ≤ U.card ∧ U.card ≤ 28)
    (M I : ℕ) (A : Finset X) (x : X → Fin n → Choice) (E : X → Shape n)
    (mem : ∀ t ∈ A, legal K V paid (x t) ∧ supported (K ∪ V) (x t))
    (st : ∀ t ∈ A, maskState (K ∪ V) (x t) M ∧ (liveSet (K ∪ V) (x t)).card = I)
    (cov : ∀ t ∈ A, coveredRows B bs w U (E t) (failedSlots M) H)
    (F : FoldState → ℚ≥0) (g : X → ℚ) (pos : ∀ t ∈ A, 0 ≤ g t)
    (rest : ∀ D ⊆ A, (∀ t ∈ D, ∀ z ∈ D, x t = x z) →
      (∀ t ∈ D, ∀ z ∈ D, rolesAt H (E t) = rolesAt H (E z)) →
      ∑ t ∈ D, g t ≤ residual S U V H *
        (F ⟨I,((S \ V) \ H).card,(((S \ V) \ H) ∩ U).card⟩ : ℚ)) :
    let p := rates R a U.card 0
    ∑ t ∈ A, runBill p (w-B) K V U (x t) * (rowFee p H U (E t) * g t) ≤
      localBill (block rho p (w-B) guard paid) F K S U M I V H := by
  intro p
  have rate : 0 < (H ∩ U).card → 2 ≤ U.card ∧ U.card ≤ 28 :=
    fun h => hr (Nonempty.mono inter_subset_right (card_pos.mp h))
  rw [localBill,mul_assoc (_ * _) (_ * _) (_ * _)]
  apply runFamily p (w-B) paid K V U dis M I A x mem st
  · exact fun t ht => mul_nonneg (rowFeeNN ..) (pos t ht)
  · exact mul_nonneg (mul_nonneg (factorNN ..) (by positivity))
      (mul_nonneg (factorNN ..) (by positivity))
  intro D sub same
  apply rowFamily ok ha lo hw stop cost bs M H U rate E D g _
    (fun t ht => pos t (sub ht)) (mul_nonneg (factorNN ..) (by positivity))
    (fun t ht => cov t (sub ht))
  intro C cd eq
  exact rest C (cd.trans sub) (fun t ht z hz => same t (cd ht) z (cd hz)) eq

#print axioms stageFamily
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
