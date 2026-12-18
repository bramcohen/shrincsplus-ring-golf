import PrepaidD
import Prepay
namespace Short2755.Primary.PaymentAudit
open Headroom Finset
set_option maxHeartbeats 3000000

def base (u : ℕ) : ℚ := Continuation.prepay u
theorem order {u : ℕ} (hu : u=16 ∨ u=32) :
    0 < credit u ∧ base u = credit u + 17 ∧ base u ≤ 2048 := by
  rcases hu with rfl|rfl <;> decide +kernel

-- All variables use units of 1/2048, including the active mass, before scaling.
theorem eitherCap {u : ℕ} (hu : u=16 ∨ u=32)
    {raw same aliases diffuse : ℚ}
    (uniform : raw ≤ 2049 - 111 + repeats)
    (owner : (2048-8-110)/(u:ℚ) ≤ same)
    (external : 8*aliasCount u/(u:ℚ)*(1-aliasLoss) ≤ aliases)
    (partition : diffuse + same + aliases ≤ raw) :
    diffuse ≤ credit u ∧ diffuse ≤ base u := by
  have h := Headroom.prepay hu uniform owner external partition
  exact ⟨h, h.trans (by rw [(order hu).2.1]; linarith)⟩

-- Terminal packed labels carry 1/8192 each. Every unmarked helper
-- has an unnormalised law. No conditional point-probability cap is used.
theorem fill {ι : Type} [Fintype ι] (x cap v : ι → ℚ) (zero blank f : ℚ)
    (low : 0 ≤ blank) (inc : ∀ i, blank ≤ v i)
    (pts : ∀ i, x i ≤ cap i) (total : zero + ∑ i, x i ≤ 4*f) :
    zero*blank + ∑ i, x i*v i ≤
      (4*f - ∑ i, cap i)*blank + ∑ i, cap i*v i := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (pts i) (sub_nonneg.mpr (inc i)))
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_right total low]

theorem pay {ι : Type} [Fintype ι] (x cap v : ι → ℚ) (zero blank f : ℚ)
    (low : 0 ≤ blank) (inc : ∀ i, blank ≤ v i)
    (pts : ∀ i, x i ≤ cap i) (total : zero + ∑ i, x i ≤ 4*f)
    (hf : 0 < f) :
    (zero*blank + ∑ i, x i*v i)/8192 ≤ f/2048 *
      (((4*f - ∑ i, cap i)*blank + ∑ i, cap i*v i)/(4*f)) := by
  apply (div_le_div_of_nonneg_right (fill x cap v zero blank f low inc pts total)
    (by norm_num : (0:ℚ) ≤ 8192)).trans
  exact le_of_eq (by field_simp; ring)

-- A fixed octal digit acts injectively on the ring. Its inverse is 1793.
abbrev Owner := Fin 2049
def advance (x : Owner) (b : Fin 8) : Owner :=
  ⟨(8*x.val+b.val)%2049, Nat.mod_lt _ (by decide)⟩

theorem inject (b : Fin 8) : Function.Injective (fun x => advance x b) := by
  intro x y h
  have he : 8*x.val+b.val ≡ 8*y.val+b.val [MOD 2049] := congrArg Fin.val h
  have ha := (he.add_right_cancel' b.val).mul_left 1793
  rw [Nat.ModEq] at ha
  apply Fin.ext
  omega

-- Drop any subset of paths after each step. Never renormalise surviving mass.
def predecessor (y : Owner) (b : Fin 8) : Owner :=
  ⟨(1793*(y.val+2049-b.val))%2049,Nat.mod_lt _ (by decide)⟩

theorem inverse (y : Owner) (b : Fin 8) : advance (predecessor y b) b = y := by
  apply Fin.ext
  simp only [advance,predecessor]
  omega

def killed (p : Owner → ℚ) (keep : Owner → Fin 8 → Bool) (y : Owner) :=
  (∑ b : Fin 8, if keep (predecessor y b) b then p (predecessor y b) else 0) / 8

theorem pointStep {p : Owner → ℚ} (hp : ∀ i, p i ≤ 1)
    (keep : Owner → Fin 8 → Bool) (y : Owner) : killed p keep y ≤ 1 := by
  unfold killed
  apply (div_le_iff₀ (by norm_num : (0:ℚ) < 8)).mpr
  apply le_trans (b := ∑ _b : Fin 8, (1:ℚ))
  · refine sum_le_sum fun i _ => ?_
    split
    · apply hp
    · norm_num
  · norm_num

theorem eleven {p : Owner → ℚ} (hp : ∀ i, p i ≤ 1)
    (steps : List (Owner → Fin 8 → Bool)) :
    ∀ i, steps.foldl killed p i ≤ 1 := by
  induction steps generalizing p with
  | nil => exact hp
  | cons k ks ih => exact ih (pointStep hp k)

#print axioms eitherCap
#print axioms pay
#print axioms inject
#print axioms inverse
#print axioms eleven
end Short2755.Primary.PaymentAudit

namespace Short2755.Primary.PaymentAudit
open Finset

def initial (U : ℕ) (a : Owner) :=
  {i : Fin (256*U) // i.val % 2049 = a.val}

theorem multiplicity {U : ℕ} (h : U=16 ∨ U=32) (a : Owner) :
    Fintype.card {i : Fin (256*U) // i.val % 2049 = a.val} ≤ U/8 := by
  let f : {i : Fin (256*U) // i.val % 2049 = a.val} → Fin (U/8) :=
    fun i => ⟨i.val.val/2049, by have e := i.val.isLt; omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have e : i.val.val/2049 = j.val.val/2049 := congrArg Fin.val eq
    apply Subtype.ext
    apply Fin.ext
    have hi := i.property
    have hj := j.property
    omega
  exact (Fintype.card_le_of_injective f inj).trans_eq (Fintype.card_fin _)

-- Uniform raw labels before any thinning, measured in 1/2048 units.
noncomputable def launch (U : ℕ) (a : Owner) : ℚ :=
  Fintype.card {i : Fin (256*U) // i.val % 2049 = a.val} * 2048 / (256 * (U:ℚ))

theorem terminal {U : ℕ} (h : U=16 ∨ U=32)
    (steps : List (Owner → Fin 8 → Bool)) (y : Owner) :
    steps.foldl killed (launch U) y ≤ 1 := by
  apply eleven
  intro i
  have m := multiplicity h i
  have m' : (Fintype.card {j : Fin (256*U) // j.val % 2049 = i.val} : ℚ) ≤ ((U/8 : ℕ) : ℚ) := by exact_mod_cast m
  have b (x : ℚ) (hx : x ≤ ((U/8 : ℕ) : ℚ)) : x * 2048 / (256*(U:ℚ)) ≤ 1 := by
    rcases h with rfl|rfl <;> norm_num at hx ⊢ <;> linarith only [hx]
  exact b _ m' 

theorem group {ι : Type} [Fintype ι] (S : Finset ι)
    (w : ι → ℚ) (cap : ℕ) (points : ∀ i, w i ≤ 1) (count : S.card ≤ cap) :
    ∑ i ∈ S, w i ≤ (cap : ℚ) := by
  have e : ∑ i ∈ S, w i ≤ ∑ _i ∈ S, (1:ℚ) := sum_le_sum fun i _ => points i
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  exact e.trans (by exact_mod_cast count)
#print axioms multiplicity
#print axioms terminal
#print axioms group
end Short2755.Primary.PaymentAudit
