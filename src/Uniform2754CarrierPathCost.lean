import Uniform2754CarrierRanked

/-! Expand the bucketed price into individual slot paths. The inner
sum has one term per initial survivor count, matching a one-pool lane. -/
namespace Uniform2754.CarrierDerivative.Ranked
open Finset CarrierRawMenu
noncomputable section

def selectPath (j e : ℕ) (f : ℕ → ℚ) (ws : List ℕ) :=
  if (indices ws).1 = j ∧ (indices ws).2.1 = e
  then ((ws.map CarrierRawMenu.fee).prod : ℚ) * f (indices ws).2.2 else 0

theorem bucket_sum (j e : ℕ) (f : ℕ → ℚ) (ps : List (List ℕ))
    (len : ∀ ws ∈ ps, ws.length ≤ 4) :
    (∑ l ∈ range 29, (bucket ps j e l : ℚ) * f l) =
      (ps.map (selectPath j e f)).sum := by
  induction ps with
  | nil => simp [bucket]
  | cons w ps ih =>
    have hw : (indices w).2.2 < 29 :=
      index_lt returned (fun x => Nat.mod_lt _ (by decide)) w (len w (by simp))
    have split (l : ℕ) : bucket (w::ps) j e l =
        (if indices w = (j,e,l) then (w.map CarrierRawMenu.fee).prod else 0) +
        bucket ps j e l := by simp [bucket]
    simp only [split,Nat.cast_add,add_mul,sum_add_distrib,List.map_cons,List.sum_cons,
      ih (fun u hu => len u (by simp [hu]))]
    congr 1
    rw [sum_eq_single_of_mem (indices w).2.2 (mem_range.mpr hw)]
    · simp [selectPath,indices,ite_mul]
    · intro l _ ne
      have h : indices w ≠ (j,e,l) := fun eq => ne (congrArg (fun z => z.2.2) eq).symm
      rw [if_neg h,Nat.cast_zero,zero_mul]

def lanes (r : Ranked) (H y l : ℕ) :=
  ∑ i ∈ range (r.a+1), (r.weights i : ℚ) *
    diff l (direct (1/256) (r.a-i) (unscale H (r.seeds i))) y

theorem fee_paths (r : Ranked) (H v y : ℕ) (len : r.menu.input.fs.length ≤ 4) :
    r.fee H v y =
      ((paths r.menu.input.fs r.a).map (selectPath (v+r.menu.input.e)
        r.menu.input.e (r.lanes H y))).sum := by
  rw [← bucket_sum _ _ _ _ (fun ws hw => (path_length _ _ _ hw).trans_le len)]
  refine sum_congr rfl fun l _ => ?_
  unfold lanes
  simp only [diff,mix,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (rise y l : ℚ)]
  rfl

#print axioms fee_paths
end
end Uniform2754.CarrierDerivative.Ranked
