import Uniform2754ChainBins
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {H : Type}
def vacantAt (r : H → Run) (j : ℕ) : ℚ := if occupied r j then 0 else 1
def maskSum (r : H → Run) : ℚ :=
  let u := vacantAt r 1
  let v := vacantAt r 2
  let w := vacantAt r 3
  1 - u - v - w + u*v + u*w + v*w - u*v*w

def keep (r : H → Run) : ℚ :=
  if occupied r 0 ∧ (∃ j, ((r j).atSlot 3).live=true) then maskSum r else 0

theorem keepEq (r : H → Run) : keep r = if retained r then 1 else 0 := by
  have e : (∀ i ∈ Icc 1 3, occupied r i) ↔
      occupied r 1 ∧ occupied r 2 ∧ occupied r 3 := by
    constructor
    · intro h
      exact ⟨h _ (by decide),h _ (by decide),h _ (by decide)⟩
    rintro ⟨a,b,c⟩ i hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    interval_cases i <;> assumption
  unfold keep retained
  rw [e]
  by_cases a : occupied r 1 <;> by_cases b : occupied r 2 <;>
    by_cases c : occupied r 3 <;> norm_num [maskSum,vacantAt,a,b,c]

-- Product tests used by the run polynomials. Intersections are exact,
-- before any upper bound on the eventual nonnegative continuation.
variable [Fintype H] [DecidableEq H]

def skip (d : ℕ) (r : Run) : ℚ := if (r.atSlot d).central then 0 else 1

theorem vacantProduct (r : H → Run) (d : ℕ) : vacantAt r d = ∏ j, skip d (r j) := by
  by_cases q : occupied r d
  · rw [vacantAt,if_pos q]
    obtain ⟨j,h⟩ := q
    exact (prod_eq_zero (mem_univ j) (by simp [skip,h])).symm
  have z (j : H) : ((r j).atSlot d).central ≠ true := fun e => q ⟨j,e⟩
  simp [vacantAt,q,skip, z]

theorem allMasks (r : H → Run) (S : Finset ℕ) (W : H → ℚ) :
    (∏ d ∈ S, vacantAt r d) * (∏ j, W j) =
    ∏ j, ((∏ d ∈ S, skip d (r j)) * W j) := by
  simp_rw [vacantProduct]
  rw [prod_comm,prod_mul_distrib]

def coeff (b : ℕ) (r : H → Run) (z : H → Fin (radix b)) (j : ℕ) :=
  (bin (radix b) (Frame.outcome b r z) j : ℚ) / (radix b * 2048)

def block (b : ℕ) (r : H → Run) (z : H → Fin (radix b)) (i : ℕ) (V : ℕ → ℚ) :=
  ∑ j ∈ range 12,
    ((1-keep r)*coeff b r z j * V 0 +
      keep r*coeff b r z j * V (if i=0 then 0 else Lanes.nextLane i j (arrivals r)))

omit [DecidableEq H] in
theorem total (b : ℕ) (r : H → Run) (z : H → Fin (radix b))
    (h : Frame.outcome b r z ≤ radix b) :
    ∑ j ∈ range 12, coeff b r z j = (Frame.outcome b r z : ℚ)/radix b :=
  binTotal b _ h

theorem blockEq (b : ℕ) (r : H → Run) (z : H → Fin (radix b)) (i : ℕ) (V : ℕ → ℚ)
    (h : Frame.outcome b r z ≤ radix b) :
    block b r z i V = row b r z i V := by
  have t := total b r z h
  by_cases hr : retained r
  · by_cases hi : i = 0
    · simp [block,keepEq,hr,hi,row,←sum_mul,t]
    simp [block,keepEq,hr,hi,row,coeff]
  simp [block,keepEq,hr,row,←sum_mul,t]

theorem rowMono (b : ℕ) (r : H → Run) (z : H → Fin (radix b))
    (i : ℕ) (U V : ℕ → ℚ) (h : ∀ j ≤ 65, U j ≤ V j) :
    row b r z i U ≤ row b r z i V := by
  unfold row
  split
  · exact mul_le_mul_of_nonneg_left (h 0 (by decide)) (by positivity)
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (h _ (min_le_left _ _)) (by positivity)

theorem price {m d x : ℚ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x)
    {p : H → Path} {v : Word44} {b : Fin 11} {r : H → Run}
    (models : ∀ j, Models (p j) (fromRoute v) (4*b.val) (r j))
    (z : H → Fin (radix b.val)) (i : ℕ) (V : ℕ → ℚ)
    (future : ∀ j ≤ 65, balance p v m d x (b.val+1) j ≤ V j) :
    debit p v b i z m d x ≤ block b.val r z i V := by
  have h := (directionFrame p (fromRoute v) b.val z).count
  rw [frameValue p v models z] at h
  rw [blockEq _ _ _ _ _ h]
  exact (debitRow models hm hd hx z i).trans (rowMono _ _ _ _ _ _ future)

#print axioms keepEq
#print axioms allMasks
#print axioms price
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
