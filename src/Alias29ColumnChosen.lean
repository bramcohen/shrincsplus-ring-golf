import Alias29ColumnPrefix
import Alias29ColumnWarm
import Alias29ColumnSlice
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
variable {l r : Shp} {o : Orc Node Ans l}
structure Warm (s : Shp) (o : Orc Node Ans s) where
  inputs : List (Inp Node s)
  nd : inputs.Nodup
  sub : ∀ i ∈ inputs, i ∈ exl merkleNodeOf rsd s o

def getRight (x : Node) : Top.Right := ⟨x.toNat % Alt131.radix, Nat.mod_lt _ (by decide)⟩
theorem getAnswer (a : Ans) : getRight (merkleNodeOf a) = asRight a := by
  apply Fin.ext
  change (merkleNodeOf a).toNat % Alt131.radix = _
  rw [← right_val]
  exact Nat.mod_eq_of_lt (asRight a).isLt

variable (h : Spacious l) (w : Warm l o)
    (t : Orc Node Ans r × (Inp Node r → Ans)) (u : Warm r t.1) (fuel : Nat)
def planFor (h : Spacious l) (w : Warm l o)
    (t : Orc Node Ans r × (Inp Node r → Ans)) (u : Warm r t.1) (fuel : Nat) :
    Top.Plan Sites where
  left := ⟨w.inputs.map (slots h o).index,fun _ => (exl merkleNodeOf rsd l o).map (slots h o).index,
    fun _ => (sel merkleNodeOf rsd l o).map (slots h o).index⟩
  right := ⟨u.inputs.map (fun j => asRight (t.2 j)),fun _ => [],
    fun _ => (luv merkleNodeOf rsd r t).map getRight⟩
  fuel := fuel

theorem warm_unique : (w.inputs.map (slots h o).index).Nodup := by
  refine List.Nodup.map_on ?_ w.nd
  intro i hi j hj e
  exact ((slots h o).back _ (w.sub i hi)).symm.trans
    ((congrArg (slots h o).pick e).trans ((slots h o).back _ (w.sub j hj)))

theorem fullSource (n : Nat) (z : Sites → Ans) (g : Inp Node l → Ans)
    (reads : ∀ i ∈ exl merkleNodeOf rsd l o, g i = z ((slots h o).index i)) :
    Sources (planFor h w t u fuel) z (join 19 n l r) ((o,g),t) := by
  let plan := planFor h w t u fuel
  change 19 = (19:Nat) ∧ ∀ xs ys, Top.fill (view (map decode z)) plan.fuel plan.left.warm plan.right.warm [] [] =
        .fallback xs ys →
      Nonempty (Access l (o,g) plan.left xs z) ∧
      ∀ v ∈ luv merkleNodeOf rsd r t, ∃ y ∈ plan.right.candidates ys.length,
        y.val = v.toNat ∧ ys.count y ≤ 1
  refine ⟨rfl,?_⟩
  intro xs ys e
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := prefix_fill e
  change xs ++ a = w.inputs.map (slots h o).index at ha
  change ys ++ b = u.inputs.map (fun i => asRight (t.2 i)) at hb
  constructor
  · have hn := warm_unique h w
    rw [←ha] at hn
    refine ⟨⟨(slots h o).index,(List.nodup_append.mp hn).1,?_,?_⟩⟩
    · intro i hi
      exact ⟨List.mem_map_of_mem hi,(reads i (sel_sub merkleNodeOf rsd l o i hi)).symm⟩
    · intro j hj
      suffices m : j ∈ (exl merkleNodeOf rsd l o).map (slots h o).index by
        obtain ⟨i,hi,eq⟩ := List.mem_map.mp m
        subst j
        exact ⟨i,hi,rfl,(reads i hi).symm⟩
      rw [Top.complete,Top.add_mem] at hj
      change j ∈ xs ∨ j ∈ (exl merkleNodeOf rsd l o).map (slots h o).index ++
        (sel merkleNodeOf rsd l o).map (slots h o).index at hj
      rcases hj with a1|a2
      · have hh := List.mem_append_left a a1
        rw [ha] at hh
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
        exact List.mem_map_of_mem (w.sub i hi)
      · rcases List.mem_append.mp a2 with q|q
        · exact q
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp q
          exact List.mem_map_of_mem (sel_sub merkleNodeOf rsd l o i hi)
  · intro v hv
    refine ⟨getRight v,List.mem_map_of_mem hv,?_⟩
    obtain ⟨i,_,rfl,un⟩ := (mem_luv merkleNodeOf rsd r t v).mp hv
    rw [getAnswer]
    refine ⟨right_val (t.2 i),?_⟩
    have hw := right_unique t u.inputs u.nd u.sub i un
    rw [←hb,List.count_append] at hw
    omega
#print axioms fullSource
end
end Alias29.Shortage
