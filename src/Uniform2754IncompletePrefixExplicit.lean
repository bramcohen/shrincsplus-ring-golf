import Uniform2754IncompletePrefixEntry
import Uniform2754IncompletePrefixScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {ι : Type} [Fintype ι] {A : Row t} {v : Term t} {C : ℚ} {h : ℕ}
variable {E : Bucket q × Ticket → Prop}

theorem explicitCover (u : ι → Stem q) (w : ι → ℚ≥0) (p : ι → Fin q → Spot → ℚ)
    (S : Finset (Finset Spot)) (time : t+11+h ≤ 46) (short : h ≤ 10)
    (sub : ∀ i, ∀ s ∈ S, s ⊆ slotsHere (u i).g h)
    (known : ∀ i, Known (u i) k t)
    (rates : ∀ i, (u i).Rates k t (slotsHere (u i).g h) (p i))
    (outer : ∀ z, E z → 1 ≤ ∑ i, (w i : ℚ) * Masks.ind ((u i).chosen k t S z))
    (zero : ∀ r ≤ q, Required v r → 0 < r → labelPrice A.roots r 0 = 0)
    (bill : ∀ r ≤ q, Required v r →
      ∑ i, (w i : ℚ) * ((u i).mass * price S A.roots (p i) r) ≤ C * (v.marks r : ℚ)) :
    PrefixCover A k v C E := by
  refine scaledFamily (fun i => (u i).entry S) w (fun i => (u i).chosen k t S) outer
    (fun _ _ hz => entriesCover hz) (fun i => (known i).entry v time short (sub i)) ?_
  intro r le req
  exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((rates i).entries (sub i) A.roots (zero r le req)) (w i).property) (bill r le req)

#print axioms explicitCover
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
