import Uniform2754IncompleteInventory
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
open _root_.Uniform2754.IncompleteRows (Roots)
set_option maxHeartbeats 2000000
variable {B : ℕ}

def labelBase (j : ℕ) : ℚ≥0 :=
  ⟨(2:ℚ)^j-1, sub_nonneg.mpr (one_le_pow₀ (by norm_num))⟩

def labelPrice (R : Roots) (r j : ℕ) : ℚ :=
  R.up r (labelBase j^(r-1))

def lagPrice (R : Roots) (r a i : ℕ) : ℚ :=
  R.up r ((1 / 2^min 2 (a-i)) * (1 / 2^(i-a))^(r-1))

theorem labelBound (R : Roots) {r : ℕ} (pos : 0 < r) (j : ℕ) :
    ((2:ℚ)^j-1)^(r-1) ≤ labelPrice R r j ^ r := by
  change ((labelBase j : ℚ))^(r-1) ≤ _
  unfold labelPrice
  exact_mod_cast R.sound r (labelBase j ^ (r-1)) pos

theorem lagBoundPrice (R : Roots) {r : ℕ} (pos : 0 < r) (a i : ℕ) :
    (1 / (2:ℚ)^min 2 (a-i)) * (1 / 2^(i-a))^(r-1) ≤ lagPrice R r a i ^ r := by
  have h := R.sound r ((1 / 2^min 2 (a-i)) * (1 / 2^(i-a))^(r-1)) pos
  unfold lagPrice
  exact_mod_cast h

theorem separateMarker (R : Roots) {r : ℕ} (pos : 0 < r) (cut : t ≤ B) (i j : ℕ) :
    anchorDiscount t (B+i) * marker t (B+i) j ^ (r-1) ≤
      (labelPrice R r j * lagPrice R r (t+11-B) i)^r / 2^((B-(t+11))*(r-1)) := by
  have m := mul_le_mul (labelBound R pos j) (lagBoundPrice R pos (t+11-B) i)
    (by positivity) (by unfold labelPrice; positivity)
  rw [anchorDiscount,show 11-(B+i-t)=t+11-B-i by omega,splitMarker,mul_pow]
  refine le_trans ?_ (div_le_div_of_nonneg_right m (by positivity))
  rw [pow_mul,div_pow,div_pow,div_pow]
  exact le_of_eq (by ring)

def separated (R : Roots) (B t : ℕ) (D : Fin n → Option Spot) (e : Shape n)
    (u : Finset (Fin n)) : ℚ :=
  ((∏ i∈u, labelPrice R u.card (stamp D i)) *
    (∏ i∈u, lagPrice R u.card (t+11-B) (e.2 i).lag)) /
      2^((B-(t+11))*(u.card-1))

theorem separatedBound (R : Roots) (D : Fin n → Option Spot) (e : Shape n)
    (cut : t ≤ B) (u : Finset (Fin n)) (pos : 0 < u.card) :
    (∏ i∈u,anchorDiscount t (B+(e.2 i).lag)) *
      (∏ i∈u,marker t (B+(e.2 i).lag) (stamp D i))^(u.card-1) ≤
        separated R B t D e u ^ u.card := by
  rw [← prod_pow,← prod_mul_distrib]
  refine le_trans (prod_le_prod (fun i _ => mul_nonneg (by unfold anchorDiscount; positivity)
    (pow_nonneg (markerNN _ _ _) _))
    (fun i _ => separateMarker R pos cut (e.2 i).lag (stamp D i))) ?_
  rw [prod_div_distrib,prod_const,prod_pow,prod_mul_distrib,separated,div_pow]

theorem separatedNN (R : Roots) (D : Fin n → Option Spot) (e : Shape n)
    (u : Finset (Fin n)) : 0 ≤ separated R B t D e u := by
  unfold separated labelPrice lagPrice
  positivity

#print axioms separatedBound
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
