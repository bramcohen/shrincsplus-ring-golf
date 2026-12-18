import Uniform2754WorkerThreeFold

namespace Uniform2754.ThreeFold
open BlockFold Finset

/-- U[i,L,x,y,z] is independent of the mask, slot and rank row. -/
abbrev Table := ℕ → ℕ → ℕ → ℕ → ℕ → ℚ

def thin (U : Table) (b g a l i x y z : ℕ) : ℚ :=
  ∑ r ∈ range (a-i+1), if band (l+r+y+z) = g then
    ((a-i).choose r : ℚ) / 2^((if b = 32 then 8 else 9)*r) * U i (l+r) x y z
  else 0

def sparseMul (w : ℚ) (v : Unit → ℚ) := if w = 0 then 0 else w * v ()

theorem sparseMul_eq (w : ℚ) (v : Unit → ℚ) : sparseMul w v = w * v () := by
  by_cases h : w = 0 <;> simp [sparseMul, h]

def ranked (R : Rates) (U : Table) (b g m k a l x y z : ℕ) :=
  ∑ i ∈ range (a+1), sparseMul (R.rank b m k (a-k) i) fun _ =>
    thin U b g a l i x y z

def slots (R : Rates) (U : Table) (b k A B C D e p l m : ℕ) :=
  let a := k+(A-e)
  let x := if b = 32 then 0 else B-p
  let y := if b = 32 then B-p else C
  ∑ g ∈ range 3, sparseMul (R.slot b g m a (e+p) l e) fun _ =>
    ranked R U b g m k a l x y D

private theorem band_mem (h : ℕ) : band h ∈ range 3 := by
  unfold band
  split_ifs <;> decide

theorem slots_eq (R : Rates) (T : Values) (b k A B C D e p l m : ℕ) :
    slots R (contract T) b k A B C D e p l m =
      ∑ i ∈ range (k+(A-e)+1), ∑ r ∈ range (k+(A-e)-i+1),
        piece R b k A B C D e p l m i r T := by
  simp only [slots, ranked, sparseMul_eq, thin, Nat.add_sub_cancel_left, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  let y := if b = 32 then B-p else C
  rw [sum_eq_single_of_mem _ (band_mem (l+r+y+D))]
  · simp only [y, if_true, piece]
    ring
  · intro g _ hg
    simp only [y] at hg
    rw [if_neg (Ne.symm hg), mul_zero, mul_zero]

def assemble (H : ℕ) (R : Rates) (b : ℕ) (U : Table) : Values := fun s =>
  let w := s.1
  let A := s.2
  if w.k+A+w.x+w.y+w.z ≤ H ∧ w.tx+w.ty+w.tz = 0 ∧
      (b = 32 → w.y = 0) ∧ (28 ≤ b → w.z = 0) then
    ∑ e ∈ range (A+1), ∑ p ∈ range (w.x+1), ∑ l ∈ range (e+p+1),
      ∑ m ∈ range 16, slots R U b w.k A w.x w.y w.z e p l m
  else 0

theorem assemble_eq (H : ℕ) (R : Rates) (b : ℕ) (T : Values) :
    assemble H R b (contract T) = kernel H R b T := by
  funext s
  simp only [assemble, kernel, slots_eq]

/-- Skip the discounted binomial sum when its source coefficient is zero. -/
def sparseU (T : Values) : Table := fun i L x y z =>
  ∑ j ∈ range (L+1), ∑ c ∈ range (z+(L-j)+1),
    sparseMul (T (row i x (y+j) c (z+(L-j)-c))) fun _ =>
      (L.factorial : ℚ) * (y+j).choose j * phi c (z+(L-j)-c) (L-j)

theorem sparseU_eq (T : Values) : sparseU T = contract T := by
  funext i L x y z
  unfold sparseU contract
  refine sum_congr rfl fun j _ => sum_congr rfl fun c _ => ?_
  rw [sparseMul_eq, mul_comm]

/-- Precompute a single finite axis. Outside the chosen slice use the original function. -/
def cache {α : Type} (n : ℕ) (f : ℕ → α) : ℕ → α :=
  let v := Array.ofFn (fun i : Fin n => f i.val)
  fun k => if h : k < n then v[k]'(by simpa [v]) else f k

theorem cache_eq {α : Type} (n : ℕ) (f : ℕ → α) : cache n f = f := by
  funext k
  unfold cache
  split <;> simp

/-- Cache the requested rectangular slice at fixed x,z. -/
def slice (I L Y x z : ℕ) (U : Table) : Table :=
  let values := cache I fun i => cache L fun l => cache Y fun y => U i l x y z
  fun i l a y d => if a = x ∧ d = z then values i l y else U i l a y d

theorem slice_eq (I L Y x z : ℕ) (U : Table) : slice I L Y x z U = U := by
  funext i l a y d
  simp only [slice, cache_eq]
  split
  · next h => rw [h.1, h.2]
  · rfl

def cached (H : ℕ) (R : Rates) (b I L Y x z : ℕ) (T : Values) : Values :=
  assemble H R b (slice I L Y x z (sparseU T))

theorem cached_eq (H : ℕ) (R : Rates) (b I L Y x z : ℕ) (T : Values) :
    cached H R b I L Y x z T = kernel H R b T := by
  rw [cached, slice_eq, sparseU_eq, assemble_eq]

#print axioms cached_eq
end Uniform2754.ThreeFold
