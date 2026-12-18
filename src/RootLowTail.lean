import RootGate
import RootIndividual
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.LowTail
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage _root_.Short2755.Primary.Grid.Join.Measure
open Finset RootBudget RootIndividual Terminal
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
noncomputable section

variable (i : Fin 31) (b : Fin (load i) → Front) (j : Fin 512)
abbrev Fund := fundsAt (split i) b
abbrev Occupied := ∃ n, home i (b n) = j
def lower := if Occupied i b j then preMass i b j / 1020 else 0

theorem pm_nn : 0 ≤ preMass i b j := by
  apply umean_nonneg
  intro p
  have := scale_pos
  unfold preScore
  split <;> positivity

theorem lower_nn : 0 ≤ lower i b j := by
  have := pm_nn i b j
  unfold lower
  split
  · exact div_nonneg this (by norm_num)
  exact le_rfl

theorem gate_bound (a : Fin (load i) → Guard) (occ : Occupied i b j) :
    1/1020 ≤ gateFraction i b a j := by
  obtain ⟨n,h⟩ := occ
  have g : gate i b a j (a n) := by
    intro d _
    exact ⟨n,h,Or.inl ⟨rfl,Or.inr le_rfl⟩⟩
  have p := single_le_sum (f:=gateScore i b a j)
    (fun x _ => by unfold gateScore; split <;> norm_num) (mem_univ (a n))
  rw [show gateScore i b a j (a n) = 1 from if_pos g] at p
  unfold gateFraction umean
  rw [size,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right p (by norm_num)

theorem floor (a : Fin (load i) → Guard) :
    lower i b j ≤ Fund i b j a := by
  unfold lower
  split
  next h =>
    unfold Fund
    rw [factorFunds i b a j]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (gate_bound i b j a h) (pm_nn i b j)
  exact groupNN _ _ _

def floorSum := ∑ j, lower i b j
def raw := RootBudget.cost univ (Fund i b)

theorem exactHigh (h : 2*d .equal ≤ floorSum i b) :
    raw i b = first univ (Fund i b) - d .equal := by
  have hd := (repricing .equal).1
  have eq (a : Fin (load i) → Guard) :
      price (∑ j, Fund i b j a) = (∑ j, Fund i b j a) - d .equal := by
    have t : 2*d .equal ≤ ∑ j, Fund i b j a :=
      h.trans (sum_le_sum fun j _ => floor i b j a)
    unfold price clip
    rw [min_eq_right t]
    field_simp
    ring
  change umean (Fin (load i) → Guard) (fun a => price (∑ j, Fund i b j a)) = _
  simp_rw [eq,sub_eq_add_neg]
  rw [umean_add,umean_const]
  exact congrArg (fun x : ℚ => x + -d .equal) (umean_sum univ (Fund i b))


-- Transformations may depend on all prefix information, but only the given
-- owner's terminal output. Other owners enter through the prefix only.
structure Action (l : ℚ) where
  slope : ℚ
  offset : ℚ
  nonneg : 0 ≤ slope
  unit : slope ≤ 1
  floor0 : 0 ≤ offset
  fit : offset ≤ (1-slope)*l

abbrev Plan := ∀ j : Fin 512, Action (lower i b j)
def affine (p : Plan i b) (j : Fin 512) (x : ℚ) := (p j).slope * x + (p j).offset
def retained (p : Plan i b) (j : Fin 512) (a : (split i).A) :=
  affine i b p j (Fund i b j a)
def estimate (p : Plan i b) := RootIndividual.adjusted univ (Fund i b) (retained i b p)

theorem affine_bound (p : Plan i b) : raw i b ≤ estimate i b p := by
  apply RootIndividual.pooled
  · intro j a
    exact add_nonneg (mul_nonneg (p j).nonneg (groupNN _ _ _)) (p j).floor0
  · intro j a
    have m := (p j).fit.trans
      (mul_le_mul_of_nonneg_left (floor i b j a) (sub_nonneg.mpr (p j).unit))
    unfold retained affine
    linarith only [m]
  · intro j k ne
    exact (joint i b j k ne (affine i b p j) (affine i b p k)).le

-- All affine terms use just the first two moments.
theorem affine_moments {A : Type} [Fintype A] [Nonempty A] (x : A → ℚ)
    (t c : ℚ) :
    umean A (fun a => t*x a+c) = t * umean A x + c ∧
    umean A (fun a => (t*x a+c)^2) =
      t^2 * umean A (fun a => (x a)^2) + 2*t*c*umean A x + c^2 := by
  constructor
  · rw [umean_add,umean_mul_left,umean_const]
  have sq (a : A) : (t*x a+c)^2 = t^2 * (x a)^2 + 2*t*c*x a + c^2 := by ring
  simp_rw [sq]
  rw [umean_add,umean_const,umean_add,umean_mul_left,umean_mul_left]

def highOr (p : Plan i b) :=
  if 2*d .equal ≤ floorSum i b then first univ (Fund i b) - d .equal else estimate i b p
theorem high_or (p : Plan i b) : raw i b ≤ highOr i b p := by
  unfold highOr
  split
  next h => exact (exactHigh i b h).le
  exact affine_bound i b p

def fallback (p : Plan i b) :=
  min (highOr i b p) (RootIndividual.adjusted univ (Fund i b)
    (fun j a => viaMoments i b j (Fund i b j a)))
theorem withFallback (p : Plan i b) : raw i b ≤ fallback i b p := by
  apply le_min (high_or i b p)
  exact RootIndividual.pooled _ _ _
    (fun j a => (moments_valid i b j (Fund i b j a) (groupNN _ _ _)).1)
    (fun j a => (moments_valid i b j (Fund i b j a) (groupNN _ _ _)).2)
    (fun j k ne => (joint i b j k ne (viaMoments i b j) (viaMoments i b k)).le)

abbrev Strategy (i : Fin 31) := ∀ b : (split i).B, Plan i b

def row (p : Strategy i) := umean (split i).B (fun b => fallback i b (p b))

theorem dominates (p : Strategy i) :
    row i p ≤ localCharge viaMoments i := umean_mono fun _ => min_le_right _ _

theorem rowBound (p : Strategy i) :
    umean (Hist i) (fun H => price (obs i H)) ≤ row i p := by
  let s := split i
  have e : umean (Hist i) (fun H => price (obs i H)) =
      umean (s.B × s.A) (fun x => price (obs i (s.unpack.symm x))) := by
    unfold umean
    rw [s.unpack.symm.sum_comp (fun H => price (obs i H)),Fintype.card_congr s.unpack.symm]
  rw [e,umean_prod]
  apply umean_mono
  intro b
  simpa only [raw,RootBudget.cost,Fund,fundsAt,partition] using withFallback i b (p b)

theorem budget (w : Row) (p : ∀ i, Strategy i) :
    total w price ≤ ∑ i, Cells.weight w i * row i (p i) :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rowBound i (p i)) (Cells.nonneg w i)

-- No second moments are needed at prefixes where the following option is selected.
def cheap := first univ (Fund i b) - floorSum i b + price (floorSum i b)

theorem first_only : raw i b ≤ cheap i b := by
  have t (a : (split i).A) :
      price (∑ j, Fund i b j a) ≤
        (∑ j, Fund i b j a) + (price (floorSum i b) - floorSum i b) := by
    have h : floorSum i b ≤ ∑ j, Fund i b j a := sum_le_sum fun j _ => floor i b j a
    have u := Flex.fullIncrement (x:=floorSum i b) (sub_nonneg.mpr h)
    rw [add_sub_cancel] at u
    linarith only [u]
  have y := umean_mono t
  let : Nonempty (split i).A := ⟨fun _ => (0,0)⟩
  rw [umean_add,umean_const,umean_sum univ (Fund i b)] at y
  change raw i b ≤ first univ (Fund i b) + _ at y
  unfold cheap
  linarith only [y]

def branch (p : Plan i b) (stop : Bool) := if stop then cheap i b else fallback i b p

theorem option (p : Plan i b) (stop : Bool) : raw i b ≤ branch i b p stop := by
  cases stop
  · exact withFallback i b p
  · exact first_only i b

abbrev Policy (i : Fin 31) := (split i).B → Bool

def hybrid (p : Strategy i) (stop : Policy i) :=
  umean (split i).B (fun b => branch i b (p b) (stop b))

theorem hybridBound (p : Strategy i) (stop : Policy i) :
    umean (Hist i) (fun H => price (obs i H)) ≤ hybrid i p stop := by
  let s := split i
  have e : umean (Hist i) (fun H => price (obs i H)) =
      umean (s.B × s.A) (fun x => price (obs i (s.unpack.symm x))) := by
    unfold umean
    rw [s.unpack.symm.sum_comp (fun H => price (obs i H)),Fintype.card_congr s.unpack.symm]
  rw [e,umean_prod]
  apply umean_mono
  intro b
  simpa only [raw,RootBudget.cost,Fund,fundsAt,partition] using option i b (p b) (stop b)

theorem hybridBudget (w : Row) (p : ∀ i, Strategy i) (stop : ∀ i, Policy i) :
    total w price ≤ ∑ i, Cells.weight w i * hybrid i (p i) (stop i) :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hybridBound i (p i) (stop i)) (Cells.nonneg w i)

-- A concrete feasible choice for a sweep, with desired residual cap c.
-- The estimates remain valid for any c and u, including rounded inputs.
def update (l c u : ℚ) (hl : 0 ≤ l) : Action l := by
  let t := min 1 (max 0 u)
  have ht : t ≤ 1 := min_le_left _ _
  have hn : 0 ≤ t := le_min zero_le_one (le_max_left _ _)
  exact ⟨t, (1-t) * min l (max 0 c), hn, ht,
    mul_nonneg (sub_nonneg.mpr ht) (le_min hl (le_max_left _ _)),
    mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht)⟩

def stopAt (R : ℚ) (i : Fin 31) : Policy i :=
  fun b => decide (R ≤ 1020 * floorSum i b)

theorem stopped (w : Row) (p : ∀ i, Strategy i) (R : ℚ) :
    total w price ≤ ∑ i, Cells.weight w i * hybrid i (p i) (stopAt R i) :=
  hybridBudget w p (stopAt R)

#print axioms exactHigh
#print axioms affine_moments
#print axioms dominates
#print axioms budget
#print axioms hybridBudget
#print axioms stopped
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.LowTail
