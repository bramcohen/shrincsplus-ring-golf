import Uniform2754CarrierThirdPiece

/-! Enumerate the whole triangular grid of input exponents, including
zero charges. Convert the checked grid into bounds on the rational
diagonal costs, independent of the supplied list of integer pieces. -/
namespace Uniform2754.CarrierThird
open CarrierDerivative Polynomial
noncomputable section

abbrev Key := ℕ × ℕ × ℕ × ℕ

def Piece.key (u : Piece) : Key := (u.a,u.x,u.j,u.y)

def domain (h lo hi : ℕ) : List Key :=
  ((List.range (h+1)).filter fun p => decide (lo ≤ h-p ∧ h-p ≤ hi)).flatMap fun p =>
    (List.range (h-p+1)).flatMap fun j =>
      (List.range (h-p-j+1)).map fun d => (p,d,j,h-p-j-d)

def basis (u : Key) (s t : ℕ) :=
  (((Piece.mk u.1 u.2.1 u.2.2.1 u.2.2.2 1).poly.coeff t).coeff s : ℚ)

def contribution (L h : ℕ) (rows : ℕ → List ThirdMenu) (s t : ℕ) (u : Key) :=
  let (p,d,j,y) := u
  (3:ℚ)^(h-j-y) * ThirdMenu.cost L j d y (rows p) * basis u s t

def grid (L h lo hi : ℕ) (rows : ℕ → List ThirdMenu) (s t : ℕ) :=
  ((domain h lo hi).map (contribution L h rows s t)).sum

theorem coeff_piece (u : Piece) (s t : ℕ) :
    (((u.poly.coeff t).coeff s) : ℚ) = (u.c : ℚ) * basis u.key s t := by
  simp only [Piece.poly,basis,Piece.key,map_one,one_mul,mul_assoc,coeff_C_mul,Nat.cast_mul]

theorem coeff_total {L h : ℕ} {rows : ℕ → List ThirdMenu} (us : List Piece)
    (rep : ∀ u ∈ us, u.represents L h rows) (s t : ℕ) :
    ((((us.map Piece.poly).sum.coeff t).coeff s) : ℚ) =
      L.factorial * 512^L * ((us.map Piece.key).map (contribution L h rows s t)).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.sum_cons,coeff_add,coeff_add,Nat.cast_add,coeff_piece,
      ih (fun v hv => rep v (by simp [hv])),List.map_cons,List.map_cons,List.sum_cons,mul_add,
      (rep u (by simp)).2.2]
    simp only [Piece.key,contribution,mul_assoc]

theorem grid_bound {L h lo hi : ℕ} {rows : ℕ → List ThirdMenu} {us : List Piece}
    (rep : ∀ u ∈ us, u.represents L h rows)
    (all : us.map Piece.key = domain h lo hi)
    (s t q : ℕ) (ok : ((us.map Piece.poly).sum.coeff t).coeff s ≤ q) :
    L.factorial * 512^L * grid L h lo hi rows s t ≤ (q : ℚ) := by
  unfold grid
  rw [← all,← coeff_total us rep]
  exact_mod_cast ok

def scale (L h : ℕ) := L.factorial * 512^L * 3^h * 2^672

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem scaled_grid {L h lo hi : ℕ} {rows : ℕ → List ThirdMenu} {us : List Piece}
    (rep : ∀ u ∈ us, u.represents L h rows)
    (all : us.map Piece.key = domain h lo hi)
    (s t q : ℕ) (ok : ((us.map Piece.poly).sum.coeff t).coeff s ≤ scale L h * q) :
    grid L h lo hi rows s t / (3^h * 2^816) ≤ (q : ℚ) / 2^144 := by
  have pay := grid_bound rep all s t _ ok
  simp only [scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] at pay
  have pos : (0 : ℚ) < L.factorial := by exact_mod_cast Nat.factorial_pos L
  have he := le_of_mul_le_mul_left (le_of_mul_le_mul_left pay pos)
    (by positivity : (0:ℚ) < 512^L)
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show (816:ℕ) = 672+144 by decide,pow_add]
  exact (mul_le_mul_of_nonneg_right he (by positivity : (0:ℚ) ≤ 2^144)).trans_eq (by ring)

#print axioms scaled_grid
end
end Uniform2754.CarrierThird
