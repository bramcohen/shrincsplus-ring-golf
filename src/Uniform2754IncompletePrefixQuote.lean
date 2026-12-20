import Uniform2754IncompletePrefixInvoice
import Uniform2754IncompletePrefixPrimary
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
variable {ι : Type} [Fintype ι] {A : Row (j.val+1)} {v : Term (j.val+1)} {C : ℚ}
variable {u : ι → Stem q} {w : ι → ℚ≥0} {h : ℕ}

theorem PrimaryCover.quoted (cov : PrimaryCover u w j k L) (p : ι → Fin q → Spot → ℚ)
    (V : ∀ i, Tilt q (j.val+1) h (u i).g) (lo : 4 ≤ q) (hi : q ≤ 28)
    (time : j.val+1+11+h ≤ 46) (short : h ≤ 10)
    (pos : 0 < L) (sites : (L:ℤ)*size h ≤ 1024) (len : ∀ i, (u i).g = L)
    (check : j.val+1+11+h < 46 → ResidualCheck q (j.val+1+11) h ((L:ℤ)*size h).toNat)
    (known : ∀ i, Known (u i) k (j.val+1))
    (rates : ∀ i, (u i).Rates k (j.val+1) (slotsHere (u i).g h) (p i))
    (zero : ∀ r ≤ q, Required v r → 0 < r → labelPrice A.roots r 0 = 0)
    (nn : ∀ i a z, 0 ≤ p i a z)
    (fee : ∀ r ≤ q, Required v r → ∃ (x a : ℚ) (ys : ι → List (Fin q)),
      0 ≤ x ∧ 0 < x^r ∧ 0 ≤ a ∧
      (∀ i, ∀ z ∈ slotsHere (u i).g h, ∑ y ∈ unused univ (ys i), p i y z ≤ a) ∧
      ∑ i, (w i : ℚ) * ((u i).mass * (V i).invoice A.roots r x a (p i) (ys i)) ≤
        C * (v.marks r : ℚ)) :
    PrefixCover A k v C (fun z : Bucket q × Ticket => ∃ f, runAt j k L f z) := by
  refine areaCover u w p V lo hi time short (fun i => by rw [len i]; omega)
    (fun i => by rw [len i]; exact sites) (fun i => by rw [len i]; exact check)
    known rates (fun _ e => cov.area e) zero ?_
  intro r le req
  obtain ⟨x,a,ys,hx,positive,ha,cap,lim⟩ := fee r le req
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((V i).billLe A.roots r hx positive ha (ys i) (nn i) (cap i)) ?_)
    (w i).property) lim
  exact mul_nonneg (probNN _) (probNN _)

#print axioms PrimaryCover.quoted
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
