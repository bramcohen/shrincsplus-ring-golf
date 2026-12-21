import Uniform2754CarrierPhysicalRow
import Uniform2754CarrierSecondMenu

/-! Interpret each second-roll column as a sum of physical lanes.
For each displacement v the incoming count is b-v. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section

def asRanked (r : SecondMenu) : Ranked := ⟨r.menu,r.weights,fun _ => []⟩

def secondLane (r : SecondMenu) (H k K x b y : ℕ) (ws : List ℕ) :=
  ∑ i ∈ range (r.a+1), ∑ h ∈ range (H+1),
    r.seed H x i h * lane false (rawBlock (asRanked r) k i ws)
      ⟨i,x,h,0,0⟩ ⟨k,K-k,b,y,0⟩

def secondPaths (H k K b y : ℕ) (r : SecondMenu) :=
  ∑ v ∈ range (b+1), ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map
    (secondLane r H k K (b-v) b y)).sum

theorem second_path (r : SecondMenu) (H k K b y v : ℕ) (hv : v ≤ b)
    (hk : k ≤ r.a) (hK : K = r.a+r.menu.input.e)
    (ws : List ℕ) (valid : (indices ws).2.1 ≤ (indices ws).1) :
    Ranked.selectPath (v+r.menu.input.e) r.menu.input.e
      (fun l => diff l (mix (1/512) r.a (fun i => r.weights i) (r.seed H (b-v))) y) ws =
    secondLane r H k K (b-v) b y ws := by
  unfold Ranked.selectPath secondLane
  split
  · rename_i hit
    simp only [diff,mix,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hp := physical false (rawBlock (asRanked r) k i ws) (b-v) y H
      (r.seed H (b-v) i) (fun h hh => by simp [SecondMenu.seed,Nat.not_le_of_lt hh])
    simp only [source,target,rawBlock,asRanked,Ranked.a,show r.menu.input.a = r.a from rfl,
      hit.1,hit.2,Nat.add_sub_cancel,Bool.false_eq_true,if_false,Nat.add_zero,Nat.add_sub_of_le hv,
      Block.departures,Block.opened,Nat.add_sub_of_le hk,rate,diff,
      show r.a-k+r.menu.input.e = K-k by omega] at hp ⊢
    rw [hp]
    ring
  · rename_i miss
    symm
    refine sum_eq_zero fun i _ => sum_eq_zero fun h _ => ?_
    rw [off,mul_zero]
    simp only [target,rawBlock,asRanked,Ranked.a,show r.menu.input.a = r.a from rfl,Bool.false_eq_true,if_false,Census.mk.injEq]
    omega

theorem second_cost (rs : List SecondMenu) (H k K b y n : ℕ)
    (shape : (rs.map asRanked).all (shaped n k K) = true) :
    SecondMenu.cost H b y rs = (rs.map (secondPaths H k K b y)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hk,hK,len,valid⟩ := shaped_ok shape (asRanked r) (by simp)
    rw [List.map_cons,List.all_cons,Bool.and_eq_true] at shape
    rw [SecondMenu.cost,ih shape.2,List.map_cons,List.sum_cons]
    congr 1
    unfold SecondMenu.fee secondRow secondPaths
    refine sum_congr rfl fun v hv => ?_
    change (∑ l ∈ range 29, (bucket (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a)
      (v+r.menu.input.e) r.menu.input.e l : ℚ) * _) = _
    rw [Ranked.bucket_sum _ _ _ (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) (fun ws hw => (path_length _ _ _ hw).trans_le len)]
    exact congrArg List.sum (List.map_congr_left fun ws hw =>
      second_path r H k K b y v (Nat.le_of_lt_succ (mem_range.mp hv)) hk hK ws (valid ws hw).1)

#print axioms second_cost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
