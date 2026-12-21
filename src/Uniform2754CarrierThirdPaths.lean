import Uniform2754CarrierThirdReturn
import Uniform2754CarrierThirdSeed
import Uniform2754CarrierPathCost

/-! Interpret the raw charge as a sum over actual menu paths, with the
incoming census expanded before fixing the residual reuse demand. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section
set_option maxHeartbeats 1400000

def block (r : ThirdMenu) (k i : ℕ) (ws : List ℕ) : Block :=
  ⟨k,r.a-k,i,(indices ws).1,(indices ws).2.1,(indices ws).2.2,
    r.weights i,(ws.map fee).prod⟩

def path (r : ThirdMenu) (L k j x y : ℕ) (ws : List ℕ) :=
  ∑ i ∈ range (r.a+1), ∑ b ∈ range (L+1), ∑ c ∈ range (L+1),
    r.mass L j x i b c * value (block r k i ws) (b-j+c) y

def mixed (r : ThirdMenu) (L j x y l : ℕ) :=
  diff l (mix (1/512) r.a (fun i => r.weights i) (r.seed L j x)) y

theorem path_value (r : ThirdMenu) (L k j x y : ℕ) (ws : List ℕ) (hk : k ≤ r.a) :
    ((ws.map fee).prod : ℚ) * mixed r L j x y (indices ws).2.2 =
    path r L k j x y ws := by
  have expand (l : ℕ) : mixed r L j x y l =
      ∑ i ∈ range (r.a+1), (r.weights i : ℚ) *
        diff l (_root_.Uniform2754.CarrierDerivative.direct (1/512) (r.a-i) (r.seed L j x i)) y := by
    simp only [mixed,diff,mix,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  simp only [expand,path,ThirdMenu.expand_return,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [value,block,Block.departures,Block.opened,Nat.add_sub_of_le hk]
  change _ = _ * (_ * _ * diff _ (_root_.Uniform2754.CarrierDerivative.direct _ _
    (ThirdMenu.point (b-j+c))) _)
  ring

def selected (r : ThirdMenu) (L k j d y v : ℕ) (ws : List ℕ) :=
  if (indices ws).1 = v+r.menu.input.e ∧ (indices ws).2.1 = r.menu.input.e then
    path r L k j (d-v) y ws else 0

theorem fee_paths (r : ThirdMenu) (L k j d y : ℕ) (hk : k ≤ r.a)
    (len : r.menu.input.fs.length ≤ 4) :
    r.fee L j d y = ∑ v ∈ range (d+1),
      ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (selected r L k j d y v)).sum := by
  unfold ThirdMenu.fee secondRow
  refine sum_congr rfl fun v _ => ?_
  change (∑ l ∈ range 29, (bucket (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a)
    (v+r.menu.input.e) r.menu.input.e l : ℚ) * mixed r L j (d-v) y l) = _
  rw [Ranked.bucket_sum _ _ _ _ (fun ws hw => (path_length _ _ _ hw).trans_le len)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ws _
  simp only [Ranked.selectPath,selected,path_value _ _ _ _ _ _ _ hk]

#print axioms fee_paths
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
