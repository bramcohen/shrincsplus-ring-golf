import Uniform2754IncompleteWaveSplit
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
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (Weight SPoly sone szero sadd row early)

inductive Test where
  | band (i : ℕ) (inner : Bool) (j : ℕ) (w : Weight) (m : ℕ)
  | central (i : ℕ) (inner : Bool) (date : ℕ)

def Test.price : Test → SPoly
  | .band _ _ _ w m => row w m
  | .central _ inner date => early inner date

inductive Scheme where
  | grant
  | fail
  | test (t : Test)
  | scale (c : ℚ≥0) (child : Scheme)
  | add (left right : Scheme)
  | join (left : Scheme) (right : ℕ → Scheme)

def Scheme.price : Scheme → SPoly
  | .grant => sone
  | .fail => szero
  | .test t => t.price
  | .scale c u => fun j l e => c * u.price j l e
  | .add u v => sadd u.price v.price
  | .join u v => combine u.price (fun j => (v j).price)

abbrev TestFee (n : ℕ) := Test → Finset (Fin n) → Finset (Fin n) → ℕ → ℚ≥0

def Scheme.cost (p : TestFee n) : Scheme → Finset (Fin n) → Finset (Fin n) → ℕ → ℚ≥0
  | .grant, E, F, l => labeled sone E.card F.card l
  | .fail, _, _, _ => 0
  | .test t, E, F, l => p t E F l
  | .scale c u, E, F, l => c * u.cost p E F l
  | .add u v, E, F, l => u.cost p E F l + v.cost p E F l
  | .join u v, E, F, l =>
    ∑ X ∈ E.powerset, ∑ Y ∈ F.powerset, ∑ r ∈ range (l+1),
      u.cost p X Y r * (v (X.card+Y.card)).cost p (E \ X) (F \ Y) (l-r)

theorem Scheme.costLe (p : TestFee n)
    (le : ∀ t E F l, p t E F l ≤ labeled t.price E.card F.card l)
    (u : Scheme) (E F : Finset (Fin n)) (l : ℕ) :
    u.cost p E F l ≤ labeled u.price E.card F.card l := by
  induction u generalizing E F l with
  | grant => exact le_rfl
  | fail => rw [cost]; exact zero_le
  | test t => exact le t E F l
  | scale c u ih =>
    rw [cost,price]
    refine le_trans (mul_le_mul' (le_refl c) (ih E F l)) ?_
    unfold labeled
    exact le_of_eq (by ring)
  | add u v ih jh =>
    rw [cost,price,labeled,sadd,mul_add]
    exact add_le_add (ih E F l) (jh E F l)
  | join u v ih jh =>
    rw [cost,price]
    refine le_trans ?_ (splitLe u.price (fun j => (v j).price) E F l)
    exact sum_le_sum fun X _ => sum_le_sum fun Y _ => sum_le_sum fun r _ =>
      mul_le_mul' (ih X Y r) (jh _ _ _ _)

#print axioms Scheme.costLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
