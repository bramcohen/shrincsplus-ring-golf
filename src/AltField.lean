import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.LucasPrimality
import Alt131
-- Lucas checker from S2795/RedFieldLucas.lean, isolated under a fresh namespace.
namespace Alt131
set_option maxHeartbeats 8000000
namespace Lucas
/-- `acc * b ^ e` modulo `m`, for `e < 2 ^ fuel`. -/
def powModGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, b, e, acc => powModGo m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

theorem powModGo_cast (m : Nat) : ∀ f b e acc : Nat, e < 2 ^ f → (powModGo m f b e acc : ZMod m) = acc * (b : ZMod m) ^ e
  | 0, b, e, acc, h => by obtain rfl : e = 0 := by simpa using h
                          simp [powModGo]
  | f + 1, b, e, acc, h => by
    rw [powModGo, powModGo_cast m f _ _ _ (by rw [pow_succ] at h; omega)]
    have e2 : (b : ZMod m) ^ e = (b : ZMod m) ^ (e % 2) * ((b : ZMod m) * b) ^ (e / 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [e2, ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp

/-- Lucas test of `p` with witness `a`; `qs` are the prime factors of `p - 1`, with multiplicity. -/
def lucasOk (p a : Nat) (qs : List Nat) : Bool :=
  decide (1 < p) && decide (qs.prod = p - 1) && decide (p - 1 < 2 ^ 130) && decide (powModGo p 130 a (p - 1) 1 % p = 1) &&
    qs.all fun q => decide (powModGo p 130 a ((p - 1) / q) 1 % p ≠ 1)

theorem prime_of_lucasOk {p a : Nat} {qs : List Nat} (hq : ∀ q ∈ qs, q.Prime) (h : lucasOk p a qs = true) : p.Prime := by
  simp only [lucasOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, hp⟩, hb⟩, h3⟩, h4⟩ := h
  have one : ∀ e, e < 2 ^ 130 → (powModGo p 130 a e 1 % p = 1 ↔ (a : ZMod p) ^ e = 1) := fun e he => by
    have := powModGo_cast p 130 a e 1 he
    rw [Nat.cast_one, one_mul] at this
    rw [← this, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1]
  refine lucas_primality p (a : ZMod p) ((one _ hb).1 h3) fun q hqp hqd => ?_
  rw [← hp] at hqd
  obtain ⟨r, hr, hd⟩ := (Nat.Prime.prime hqp).dvd_prod_iff.1 hqd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hqp (hq r hr)).1 hd
  exact fun hc => h4 q hr ((one _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb)).2 hc)

theorem prime_141671 : Nat.Prime 141671 :=
  prime_of_lucasOk (a := 17) (qs := [2, 5, 31, 457])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
theorem prime_252589 : Nat.Prime 252589 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 3, 7, 31, 97])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
theorem prime_13134629 : Nat.Prime 13134629 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 13, 252589])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_252589, by simp⟩) (by decide +kernel)
theorem prime_264221 : Nat.Prime 264221 :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 5, 11, 1201])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
theorem prime_4755979 : Nat.Prime 4755979 :=
  prime_of_lucasOk (a := 2) (qs := [2, 3, 3, 264221])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_264221, by simp⟩) (by decide +kernel)
theorem prime_684860977 : Nat.Prime 684860977 :=
  prime_of_lucasOk (a := 5) (qs := [2, 2, 2, 2, 3, 3, 4755979])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_4755979, by simp⟩) (by decide +kernel)
theorem prime_4183130847517 : Nat.Prime 4183130847517 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 3, 509, 684860977])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_684860977, by simp⟩) (by decide +kernel)
theorem prime_10781 : Nat.Prime 10781 :=
  prime_of_lucasOk (a := 10) (qs := [2, 2, 5, 7, 7, 11])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
theorem prime_1869341 : Nat.Prime 1869341 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 5, 11, 29, 293])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
theorem prime_7456745168771 : Nat.Prime 7456745168771 :=
  prime_of_lucasOk (a := 2) (qs := [2, 5, 37, 10781, 1869341])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_10781, prime_1869341, by simp⟩) (by decide +kernel)
end Lucas
open Lucas
theorem prime_PF : Nat.Prime PF :=
  prime_of_lucasOk (a := 3) (qs := [2, 3, 141671, 13134629, 4183130847517, 7456745168771])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, prime_141671, prime_13134629, prime_4183130847517, prime_7456745168771, by simp⟩) (by decide +kernel)
#print axioms prime_PF

namespace Grouped

def nGrps (l : Nat) := (N l + 11) / 12
def leaves (l g : Nat) := min 12 (N l - 12 * g)
def calls (l g : Nat) := leaves l g + 1
def coefs (l g : Nat) := 2 * leaves l g + 1

theorem counts : nGrps 0 = 43 ∧ nGrps 1 = 83 ∧ nGrps 2 = 43 ∧ nGrps 3 = 35 ∧
    groups = 11564504611 := by decide +kernel

theorem leaf_index {l i : Nat} (hi : i < N l) :
    i / 12 < nGrps l ∧ i % 12 < leaves l (i / 12) := by
  unfold nGrps leaves
  omega

theorem sizes {l g : Nat} (hl : l < 4) (hg : g < nGrps l) :
    leaves l g = if g + 1 = nGrps l then (if l = 3 then 4 else 8) else 12 := by
  unfold leaves nGrps at *
  interval_cases l <;> norm_num [N] at * <;> split <;> omega

/-- Largest whole-bit exponent in the sufficient room inequality for each group. -/
theorem room (l g : Nat) :
    PF ^ coefs l g * 2 ^ 127 ≤ 2 ^ (256 * calls l g) ∧
    2 ^ (256 * calls l g) < PF ^ coefs l g * 2 ^ 128 := by
  have key : ∀ k < 13, PF ^ (2*k+1) * 2^127 ≤ 2^(256*(k+1)) ∧
      2^(256*(k+1)) < PF ^ (2*k+1) * 2^128 := by decide +kernel
  exact key _ (by unfold leaves; omega : leaves l g < 13)

theorem prod_room : 2 * groups * 2^92 ≤ 2^127 ∧ 2^127 < 2 * groups * 2^93 :=
  by decide +kernel

abbrev Point := Fin 12 × Fin 22
def ptNat (x : Point) := 22 * x.1.val + x.2.val + 1
def pt (x : Point) : ZMod PF := ptNat x

theorem pt_lt (x : Point) : ptNat x < PF := by
  exact lt_of_le_of_lt (by unfold ptNat; omega : ptNat x ≤ 264) bias.2.1

theorem pt_injective : Function.Injective pt := by
  intro x y h
  unfold pt at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (pt_lt x), Nat.mod_eq_of_lt (pt_lt y)] at h
  unfold ptNat at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

local instance : Fact (Nat.Prime PF) := ⟨prime_PF⟩

def eval {n : Nat} (a : Fin n → ZMod PF) (x : Point) :=
  ∑ j, pt x ^ j.val * a j

/-- Interpolation at any n distinct chain positions for n coefficients. -/
theorem start_wise {n : Nat} (x : Fin n → Point) (hx : Function.Injective x) :
    Function.Bijective (fun (a : Fin n → ZMod PF) i => eval a (x i)) := by
  apply Finite.injective_iff_bijective.mp
  intro a b h
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (pt_injective.comp hx)
  intro i
  simpa [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, eval, Function.comp_def] using
    sub_eq_zero.mpr (congrFun h i)

#print axioms start_wise
end Grouped
end Alt131
