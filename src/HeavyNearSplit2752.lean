import HeavyNearColumns2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open GuardPower.Exchange PhysicalRanks
variable (s : Source q) (l : Timeline) (c : List Arc → ℕ)
  (N : Fin 5) (d : Fin N.val → ↥shifts) (x : Core k)
  (S : Finset (Fin q)) (v : Data)
variable (hj : j < 36) (L : Finset (Index k l N q)) (G : ℚ)

theorem paid {I : Type} [Fintype I] (f a : Setting) (P R : I → ℚ) (A : ℚ)
    (eq : ∑ i, R i = A) (rows : ∀ i, GroupBound v k j l f a (P i) (R i * G)) :
    Groups v k j l f a (∑ i, P i) (A * G) :=
  Groups.cover P (fun i => R i * G) le_rfl (by rw [← sum_mul,eq]) rows

theorem split_cost (gn : 0 ≤ G) (live : ∀ u ∈ L, 0 < priceAt s k j l c N d x S u)
    (enum : ∀ u ∈ L, Enumerated u.2.2.1)
    (cols : Costs k j s l c N d x S v hj L G)
    (B : ℚ) (le : B ≤ ∑ u ∈ L, priceAt s k j l c N d x S u) :
    Split v k j l (take j hj x.2) G B := by
  let P := priceAt s k j l c N d x S
  let X := take j hj x.2
  let A := basic (q:=q) k j l N x hj
  let U := waived (q:=q) k j l N x hj
  let V := required (q:=q) k j l N x hj
  refine ⟨∑ m, portion L P (A m),fun z b => ∑ w, portion L P (U z b w),
    fun z b => ∑ m, portion L P (V z b m),le.trans (cover L P
      (fun u h => (live u h).le) A U V (fun u h => alternative k j l N x hj u (enum u h))),
    ?_,?_,?_⟩
  · refine paid k j l v G _ _ _ _ _ (baseRate_sum v X) fun m => ?_
    exact regular_group k j s l c N d x S v L live empty (A m) _
      (mul_nonneg (baseRate_nn ..) gn) (cols.base m)
  · intro z b
    have e : atOne z none = empty := by funext i; simp [atOne,empty]
    rw [e]
    refine paid k j l v G _ _ _ _ _ (freeRate_sum j v X (time z b)) fun w => ?_
    exact regular_group k j s l c N d x S v L live _ (U z b w) _
      (mul_nonneg (freeRate_nn ..) gn) (cols.free z b w)
  intro z b
  refine paid k j l v G _ _ _ _ _ (forcedRate_sum j v X (time z b)) fun m => ?_
  exact required_group k j s l c N d x S v hj L live z b m _
    (mul_nonneg (forcedRate_nn ..) gn) (cols.force z b m)
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.paid
#print axioms MarkerTerms.NearArc.split_cost
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
