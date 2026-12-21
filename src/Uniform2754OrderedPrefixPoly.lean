import Uniform2754OrderedKeptRoles
namespace Uniform2754.OrderedAssign.Prefix
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

variable {I : Type} [DecidableEq I] {V : Finset I} {i : I}

def coeff (W : I → ℚ) (V : Finset I) (n : ℕ) :=
  (n.factorial:ℚ) * ∑ T ∈ V.powersetCard n, ∏ a ∈ T, W a

theorem insert_coeff (W : I → ℚ) (hi : i ∉ V) (n : ℕ) :
    coeff W (insert i V) (n+1) =
    coeff W V (n+1) + (n+1:ℚ) * W i * coeff W V n := by
  have notin {T : Finset I} (ht : T ∈ V.powersetCard n) : i ∉ T :=
    fun q => hi ((mem_powersetCard.mp ht).1 q)
  unfold coeff
  rw [powersetCard_succ_insert hi,sum_union,sum_image]
  · have h : (∑ T ∈ V.powersetCard n, ∏ a ∈ insert i T, W a) =
        W i * ∑ T ∈ V.powersetCard n, ∏ a ∈ T, W a := by
      rw [mul_sum]
      exact sum_congr rfl fun T ht => prod_insert (notin ht)
    rw [h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  · intro U hu T ht same
    simpa [notin hu,notin ht] using congrArg (fun S : Finset I => S.erase i) same
  rw [disjoint_left]
  intro S hS h
  obtain ⟨U,_,rfl⟩ := mem_image.mp h
  exact hi ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))

def update (x : ℚ) (P : ℕ → ℚ) : ℕ → ℚ
  | 0 => P 0
  | n+1 => P (n+1) + (n+1:ℚ)*x*P n

def poly (xs : List ℚ) := xs.foldr update (fun n => if n=0 then 1 else 0)

theorem fold_coeff (W : I → ℚ) (xs : List I) (h : xs.Nodup) :
    poly (xs.map W) = coeff W xs.toFinset := by
  induction xs with
  | nil =>
    funext n
    cases n with
    | zero => simp [poly,coeff]
    | succ n =>
      have e : (∅ : Finset I).powersetCard (n+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [poly,coeff,e]
  | cons i xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.toFinset_cons]
    change update (W i) (poly (xs.map W)) = _
    rw [ih nd]
    funext n
    cases n with
    | zero => simp [update,coeff]
    | succ n => exact (insert_coeff W (by simpa) n).symm

#print axioms fold_coeff
end
end Uniform2754.OrderedAssign.Prefix
