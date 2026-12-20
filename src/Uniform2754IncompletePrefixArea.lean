import Uniform2754IncompletePrefixSum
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
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem
variable {ι : Type} [Fintype ι] {A : Row t} {v : Term t} {C : ℚ} {h : ℕ}
variable {E : Bucket q × Ticket → Prop}

def rooted (u : Stem q) (k : Fin 3) (t : ℕ) (z : Bucket q × Ticket) :=
  u.here k z ∧ Many.roots u.f (Event.tapes k z.1) (t+11) (46-(t+11)) u.g

theorem areaCover (u : ι → Stem q) (w : ι → ℚ≥0) (p : ι → Fin q → Spot → ℚ)
    (V : ∀ i, Tilt q t h (u i).g) (lo : 4 ≤ q) (hi : q ≤ 28)
    (time : t+11+h ≤ 46) (short : h ≤ 10)
    (pos : ∀ i, 0 < (u i).g) (sites : ∀ i, (u i).g*size h ≤ 1024)
    (check : ∀ i, t+11+h < 46 → ResidualCheck q (t+11) h ((u i).g*size h).toNat)
    (known : ∀ i, Known (u i) k t)
    (rates : ∀ i, (u i).Rates k t (slotsHere (u i).g h) (p i))
    (outer : ∀ z, E z → 1 ≤ ∑ i, (w i : ℚ) * Masks.ind ((u i).rooted k t z))
    (zero : ∀ r ≤ q, Required v r → 0 < r → labelPrice A.roots r 0 = 0)
    (bill : ∀ r ≤ q, Required v r →
      ∑ i, (w i : ℚ) * ((u i).mass * (V i).bill A.roots (p i) r) ≤ C * (v.marks r : ℚ)) :
    PrefixCover A k v C E := by
  refine scaledFamily (fun i => (u i).offer (V i)) w (fun i => (u i).rooted k t) outer
    (fun i _ hz => offers hz.1 (V i) lo hi hz.2 (pos i) time (sites i) (check i))
    (fun i => (known i).admits (V i) v time short) ?_
  intro r le req
  exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((rates i).total (V i) A.roots (zero r le req)) (w i).property) (bill r le req)

#print axioms areaCover
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
