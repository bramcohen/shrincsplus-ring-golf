import TrioPath
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def rho : ℚ := 9/10
theorem rhoP : 0 < rho := by norm_num [rho]
theorem rhoL : rho < 1 := by norm_num [rho]
theorem rhoPow (j : ℕ) : rho^(j+1) < rho^j := by
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos rhoP _) rhoL

-- The zero rank count is killed immediately by the recurrence.
structure Knot where
  j : ℕ
  t : ℚ
  t0 : 0 ≤ t
  t1 : t ≤ 1

def Knot.val (k : Knot) := k.t*rho^k.j + (1-k.t)*rho^(k.j+1)
theorem Knot.nn (k : Knot) : 0 ≤ k.val :=
  add_nonneg (mul_nonneg k.t0 (pow_nonneg rhoP.le _))
    (mul_nonneg (sub_nonneg.mpr k.t1) (pow_nonneg rhoP.le _))

def bracket {x : ℚ} (hx : 1/255 ≤ x) (hy : x ≤ 1) : Knot :=
  let h : ∃ j : ℕ, rho^(j+1) ≤ x := ⟨52,le_trans (by decide +kernel : rho^(52+1) ≤ 1/255) hx⟩
  let j := Nat.find h
  have above : x ≤ rho^j := by
    cases e : j with
    | zero => simpa using hy
    | succ n =>
      exact le_of_not_ge (Nat.find_min h (show n < Nat.find h by change n < j; omega))
  have below : rho^(j+1) ≤ x := Nat.find_spec h
  have pos := sub_pos.mpr (rhoPow j)
  ⟨j, (x-rho^(j+1))/(rho^j-rho^(j+1)),
    div_nonneg (sub_nonneg.mpr below) pos.le,
    (div_le_one pos).mpr (sub_le_sub_right above _)⟩
theorem bracketVal {x : ℚ} (hx : 1/255 ≤ x) (hy : x ≤ 1) :
    (bracket hx hy).val = x := by
  have eq (j : ℕ) : (x-rho^(j+1))/(rho^j-rho^(j+1))*rho^j +
      (1-(x-rho^(j+1))/(rho^j-rho^(j+1)))*rho^(j+1) = x := by
    have h := (sub_pos.mpr (rhoPow j)).ne'
    field_simp
    ring
  exact eq _

variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (p : Phys)
theorem rankSmall (s : Fin 14) (h : cuts i B R p s ≠ 0) : 1/255 ≤ cuts i B R p s := by
  unfold cuts ratioAt umean at *
  simp only [Word,Fintype.card_fin,Nat.cast_ofNat] at h ⊢
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have w : ∃ a, localAt (16*2^layer i) (liftPath p) B s (R s) a := by
    by_contra! e
    simp [e] at h
  obtain ⟨a,ha⟩ := w
  apply le_trans _ (single_le_sum (f:=fun a : Word =>
    if localAt (16*2^layer i) (liftPath p) B s (R s) a then (1 : ℚ) else 0)
    (fun _ _ => by split <;> norm_num) (mem_univ a))
  rw [if_pos ha]
#print axioms rankSmall
#print axioms bracketVal
end
end Short2755.Primary.Trio
