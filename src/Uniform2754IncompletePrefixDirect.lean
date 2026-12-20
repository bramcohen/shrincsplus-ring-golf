import Uniform2754IncompletePrefixConcrete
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
variable {A : Row (j.val+1)} {h : ℕ}

def areaLimit (A : Row t) (q L : ℕ) : ℚ :=
  2 * ((premium A.moment q 0 (A.tiltPrice L) * A.area L : ℚ≥0) : ℚ)

def AreaChecks (A : Row (j.val+1)) (k : Fin 3) (q L h : ℕ) :=
  (j.val+1+11+h < 46 → ResidualCheck q (j.val+1+11) h ((L:ℤ)*size h).toNat) ∧
    ∃ V : Tilt q (j.val+1) h L, ∀ r ≤ q, Required (A.tilt L) r →
      (0 < r → labelPrice A.roots r 0 = 0) ∧
      ∑ x : Index j k L q, (primary x).mass * V.bill A.roots (prices x) r ≤
        areaLimit A q L * ((A.tilt L).marks r : ℚ)

theorem AreaChecks.cover (checks : AreaChecks (j:=j) A k q L h)
    (lo : 4 ≤ q) (hi : q ≤ 28) (time : j.val+1+11+h ≤ 46) (short : h ≤ 10)
    (pos : 0 < L) (sites : (L:ℤ)*size h ≤ 1024) :
    PrefixCover A k (A.tilt L) (areaLimit A q L)
      (fun z : Bucket q × Ticket => ∃ w, runAt j k L w z) := by
  obtain ⟨check,V,bill⟩ := checks
  refine areaCover (h:=h) (fun x : Index j k L q => primary x) (fun _ => 1) prices
    (fun _ => V) lo hi time short (fun _ => (by exact_mod_cast pos : (0:ℤ) < L)) (fun _ => sites)
    (fun _ => check) (fun x => primaryKnown x (by omega)) (fun x => primaryRates x time)
    (fun _ e => (primaryCover j k L q).area e)
    (fun r le req => (bill r le req).1) ?_
  intro r le req
  simp only [NNRat.coe_one,one_mul]
  exact (bill r le req).2

#print axioms AreaChecks.cover
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
