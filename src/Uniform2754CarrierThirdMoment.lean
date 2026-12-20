import Uniform2754CarrierThirdDomain

/-! The rational grid records the coefficients of a two-variable
moment polynomial. S and D include one factor of one third each. -/
namespace Uniform2754.CarrierThird
open CarrierDerivative Polynomial CarrierPacked
noncomputable section
set_option maxHeartbeats 2000000

abbrev BiQ := Polynomial (Polynomial ℚ)
def scalar : ℚ →+* BiQ := C.comp C
def A : BiQ := 1 + X
def B : BiQ := 1 + C X + X
def S : BiQ := scalar (1/3) * C X
def D : BiQ := scalar (1/3) * (3 + C X + X)

def formal (p d j y : ℕ) (q : ℚ) : BiQ :=
  A^p * B^d * S^j * D^y * scalar q

def castBi : Bi →+* BiQ := mapRingHom (mapRingHom (Nat.castRingHom ℚ))

theorem basis_cast (p d j y : ℕ) :
    castBi (Piece.mk p d j y 1).poly =
      A^p * B^d * (C X)^j * (3+C X+X)^y := by
  simp [castBi,Piece.poly,A,B]

theorem formal_coeff (p d j y s t : ℕ) (q : ℚ) :
    (((formal p d j y q).coeff t).coeff s) =
      (1/3:ℚ)^(j+y) * q * basis (p,d,j,y) s t := by
  have eq : formal p d j y q =
      scalar ((1/3:ℚ)^(j+y) * q) * castBi (Piece.mk p d j y 1).poly := by
    rw [basis_cast,formal,S,D,mul_pow,mul_pow,map_mul,map_pow,pow_add]
    ring
  rw [eq]
  simp only [scalar,RingHom.comp_apply,coeff_C_mul]
  simp [castBi,basis,coeff_map]

def formalGrid (L h lo hi : ℕ) (rows : ℕ → List ThirdMenu) :=
  ((domain h lo hi).map fun u =>
    formal u.1 u.2.1 u.2.2.1 u.2.2.2
      (ThirdMenu.cost L u.2.2.1 u.2.1 u.2.2.2 (rows u.1))).sum

theorem domain_le {h lo hi : ℕ} {u : Key} (hu : u ∈ domain h lo hi) :
    u.2.2.1 + u.2.2.2 ≤ h := by
  simp only [domain,List.mem_flatMap,List.mem_filter,List.mem_range,List.mem_map] at hu
  obtain ⟨p,_,j,hj,d,hd,rfl⟩ := hu
  dsimp
  omega

theorem formal_grid (L h lo hi : ℕ) (rows : ℕ → List ThirdMenu) (s t : ℕ) :
    (((formalGrid L h lo hi rows).coeff t).coeff s) * 3^h = grid L h lo hi rows s t := by
  unfold formalGrid grid
  have good := fun (u : Key) (hu : u ∈ domain h lo hi) => domain_le hu
  generalize domain h lo hi = us at *
  induction us with
  | nil => simp
  | cons u us ih =>
    obtain ⟨p,d,j,y⟩ := u
    have le : j+y ≤ h := good (p,d,j,y) (by simp)
    simp only [List.map_cons,List.sum_cons,coeff_add,add_mul,ih (fun v hv => good v (by simp [hv])),
      formal_coeff,contribution]
    congr 1
    have pow : (3:ℚ)^h = 3^(j+y) * 3^(h-j-y) := by
      rw [← pow_add,show j+y+(h-j-y)=h by omega]
    rw [pow]
    have inv : (1/3:ℚ)^(j+y) * 3^(j+y) = 1 := by rw [← mul_pow]; norm_num
    conv => rhs; rw [← one_mul ((3:ℚ)^(h-j-y)),← inv]
    ring

#print axioms formal_grid
end
end Uniform2754.CarrierThird
