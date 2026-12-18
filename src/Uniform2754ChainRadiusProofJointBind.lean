import Uniform2754ChainRadiusProofJointMap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint
open Polynomial

def kindsList : List (ℕ × ℕ) := [(1,0),(1,1),(2,0),(2,1),(4,0),(4,1),(8,0),(8,1)]

def ticket (k : ℕ × ℕ) : ℚ × ℕ := ((k.1:ℚ)/2048,k.2)

def factor (b : ℕ) (k : ℕ × ℕ) : ℕ[X] :=
  Polynomial.C k.1 * Polynomial.X^(b+k.2) + 1

def restore (L : List PoolBlock) : List PoolBlock :=
  kindsList.map fun k => ⟨poolCounts L (ticket k),k.1,k.2⟩

theorem groupPower (b : ℕ) (L : List PoolBlock) :
    series ((restore L).map (terms b)) =
      ∏ k ∈ kindsList.toFinset,(factor b k)^(poolCounts L (ticket k)) := by
  have z (K : List (ℕ × ℕ)) (nd : K.Nodup) :
      series ((K.map fun k => PoolBlock.mk (poolCounts L (ticket k)) k.1 k.2).map (terms b)) =
        ∏ k ∈ K.toFinset, (factor b k)^(poolCounts L (ticket k)) := by
    induction K with
    | nil => simp [series]
    | cons k K ih =>
      obtain ⟨off,ok⟩ := List.nodup_cons.mp nd
      rw [List.toFinset_cons,prod_insert (by simpa using off),List.map_cons,List.map_cons,series,ih ok]
      rfl
  exact z _ (by decide)

theorem seriesRestore (b : ℕ) (L : List PoolBlock)
    (ok : ∀ c ∈ L,c.unit ∈ [1,2,4,8] ∧ c.recent ≤ 1) :
    series ((restore L).map (terms b)) = series (L.map (terms b)) := by
  rw [groupPower]
  induction L with
  | nil => simp [poolCounts,series]
  | cons c L ih =>
    have hv := ok c (by simp)
    have mem : (c.unit,c.recent) ∈ kindsList.toFinset := by
      simp [kindsList]
      simp at hv
      omega
    have eq (k : ℕ × ℕ) :
        poolCounts (c::L) (ticket k) =
          (if (c.unit,c.recent)=k then c.n else 0) + poolCounts L (ticket k) := by
      simp [poolCounts,ticket,Prod.ext_iff,div_left_inj' (by norm_num : (2048:ℚ) ≠ 0)]
    simp only [eq,pow_add,prod_mul_distrib]
    rw [ih (fun j hj => ok _ (by simp [hj])),List.map_cons,series]
    rw [prod_eq_single_of_mem (c.unit,c.recent) mem (fun k _ hk =>
      by rw [if_neg (Ne.symm hk),pow_zero]),if_pos rfl]
    rfl
#print axioms seriesRestore
end Joint

namespace Joint
open Polynomial

def residual (freq : Code → ℕ) (x : Summary8) :=
  keys.map fun k => Assignment.Block.mk (kinds freq k - x.2 (.kind k)) k.1 k.2

theorem stockKinds (freq : Code → ℕ) (k : ℚ × ℕ) :
    stock freq ten (.kind k) = kinds freq k := by
  let V := fun c : Code => if ((c.2.2.1:ℚ)/2048,c.2.2.2)=k then 1 else (0:ℕ)
  have z (K : List Code) (nd : K.Nodup) :
      stock freq K (.kind k) = ∑ c ∈ K.toFinset, freq c * V c := by
    induction K with
    | nil => simp [stock]
    | cons c K ih =>
      obtain ⟨off,ok⟩ := List.nodup_cons.mp nd
      rw [List.toFinset_cons,sum_insert (by simpa using off),←ih ok]
      simp [stock,feature,V]
  exact z _ (by decide)

theorem restoreResidual {freq : Code → ℕ} {x : Summary8} {L : List PoolBlock}
    (ok : Compatible freq ten x L) : residual freq x = (restore L).map blocks := by
  have eq (k : ℚ × ℕ) : kinds freq k - x.2 (.kind k) = poolCounts L k := by
    rw [←stockKinds,←ok.2.1 k,Nat.add_sub_cancel]
  unfold residual
  simp only [eq]
  rfl

def moment (a k b : ℕ) (L : List Assignment.Block) :=
  Assignment.aggregate L (fun i j => (2048:ℚ)^i * if b*i+j+a=k then 1 else 0)

theorem missingMoment (a k b : ℕ) (L : List PoolBlock) :
    moment a k b (L.map blocks) = ((series (L.map (terms b)) * Polynomial.X^a).coeff k : ℚ) := by
  unfold moment
  rw [transform b L (fun x => if x+a=k then 1 else 0),coeff_mul_X_pow']
  split
  · rename_i h
    have e : (fun x : ℕ => if x+a=k then (1:ℚ) else 0) =
        (fun x => if x=k-a then 1 else 0) := by
      funext x;split_ifs <;> first | rfl | omega
    rw [e,moments]
  rename_i h
  have z : (fun x : ℕ => if x+a=k then (1:ℚ) else 0) =
      (fun x => (0:ℚ) * (1:ℚ)) := by
    funext x;rw [if_neg (by omega),zero_mul]
  rw [z,scalar _ 0 (fun _ => 1),zero_mul,Nat.cast_zero]

theorem combinedRead (freq : Code → ℕ) (p y h b R k : ℕ)
    (safe : jointPack b 1 (ten.map (groupOf p y h freq)) < R) :
    binSum (catalogue freq) (fun x => moment (position p y h x.1) k b (residual freq x)) =
      (_root_.Uniform2754.Small.Packed.limb R (jointPack b R (ten.map (groupOf p y h freq))) k : ℚ) := by
  rw [←jointRead b R _ k safe]
  refine mapCodes p y h freq ten (fun _ t => t) _ _ ?_
  intro x L ok
  rw [restoreResidual ok,missingMoment,seriesRestore b L ok.2.2]
  exact (missingMoment _ _ b L).symm

#print axioms combinedRead
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
