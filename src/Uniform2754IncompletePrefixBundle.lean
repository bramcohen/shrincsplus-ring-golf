import Uniform2754IncompletePrefixIndicator
import Uniform2754IncompletePrefixFamily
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
variable {u : Stem q} {h : ℕ} {z : Bucket q × Ticket}

abbrev Bundle (g : ℤ) (h : ℕ) (q : ℕ) :=
  Σ b : ↥(slotsHere g h).powerset, ↥b.val ↪ Fin q

def offer (u : Stem q) (v : Tilt q t h u.g) (i : Bundle u.g h q) :=
  u.box i.2 (v.pay i.1.val)

theorem offers (ok : u.here k z) (v : Tilt q t h u.g) (lo : 4 ≤ q) (hi : q ≤ 28)
    (roots : Many.roots u.f (Event.tapes k z.1) (t+11) (46-(t+11)) u.g) (pos : 0 < u.g)
    (time : t+11+h ≤ 46) (sites : u.g*size h ≤ 1024)
    (check : t+11+h < 46 → ResidualCheck q (t+11) h (u.g*size h).toNat) :
    1 ≤ ∑ i, ((u.offer v i).weight : ℚ) * Masks.ind ((u.offer v i).hits k t z) := by
  rw [Fintype.sum_sigma]
  have cost := indicator ok v lo hi roots pos time sites check
  rw [←Finset.sum_attach] at cost
  exact cost

theorem Known.admits (m : Known u k t) (v : Tilt q t h u.g) (term : Term t)
    (time : t+11+h ≤ 46) (short : h ≤ 10) (i : Bundle u.g h q) :
    Admits term k (u.offer v i) := by
  have ok := term.allowed
  unfold Admits
  cases e : term.route with
  | path => exact m.ready i.2 _
  | cut B =>
    rw [e] at ok
    exact m.visible i.2 _ (mem_powerset.mp i.1.property) time short ok

#print axioms offers
#print axioms Known.admits
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
