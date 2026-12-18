import Alias29ColumnPairs
namespace Alias29.Shortage.Replay
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7500
set_option exponentiation.threshold 10000

variable {l r : Shp} {o : Orc Node Ans l} (h : Spacious l) (w : Warm l o)
    (t : Orc Node Ans r × (Inp Node r → Ans)) (u : Warm r t.1) (fuel : Nat)
    (z : Sites → Ans) (g : Inp Node l → Ans)
    (reads : ∀ i ∈ exl merkleNodeOf rsd l o, g i = z ((slots h o).index i))

include reads in
theorem asValues (inputs : List (Inp Node l)) (sub : ∀ i ∈ inputs, i ∈ exl merkleNodeOf rsd l o) :
    (inputs.map (slots h o).index).map (val z) = inputs.map (fun i => merkleNodeOf (g i)) := by
  rw [List.map_map]
  exact List.map_congr_left fun i hi => congrArg merkleNodeOf (reads i (sub i hi)).symm

include reads in
theorem offered (xs : List Sites) (ys : List Top.Right)
    (e : Top.fill (vis z) fuel (planFor h w t u fuel).left.warm (planFor h w t u fuel).right.warm [] [] =
        .fallback xs ys) :
    (Top.batch (planFor h w t u fuel).left (vis z).equal xs).map (val z) =
      luv merkleNodeOf rsd l (o,g) ∧
    (Top.batch (planFor h w t u fuel).right (· == ·) ys).map rval = luv merkleNodeOf rsd r t := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := prefix_fill e
  change xs ++ a = w.inputs.map (slots h o).index at ha
  change ys ++ b = u.inputs.map (fun i => asRight (t.2 i)) at hb
  constructor
  · have hn := warm_unique h w
    rw [←ha] at hn
    have full : ((exl merkleNodeOf rsd l o).map (slots h o).index).Nodup := by
      refine List.Nodup.map_on ?_ (exl_nodup _ _ _ _)
      intro i hi j hj eq
      exact ((slots h o).back _ hi).symm.trans
        ((congrArg (slots h o).pick eq).trans ((slots h o).back _ hj))
    unfold vis
    rw [fromReplay (planFor h w t u fuel).left z xs
      (perm (planFor h w t u fuel).left xs (List.nodup_append.mp hn).1 full ?_ ?_)]
    · change lon (((exl merkleNodeOf rsd l o).map (slots h o).index).map (val z))
        (((sel merkleNodeOf rsd l o).map (slots h o).index).map (val z)) = _
      rw [asValues h z g reads _ (fun _ h => h),asValues h z g reads _ (sel_sub _ _ _ _)]
      rfl
    · intro i hi
      have m := List.mem_append_left a hi
      rw [ha] at m
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact List.mem_map_of_mem (w.sub x hx)
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      exact List.mem_map_of_mem (sel_sub _ _ _ _ _ hx)
  · rw [right _ _ ?_]
    · change ((luv merkleNodeOf rsd r t).map getRight).map rval = _
      rw [List.map_map]
      conv_rhs => rw [←List.map_id (luv merkleNodeOf rsd r t)]
      apply List.map_congr_left
      intro v hv
      obtain ⟨i,_,rfl,_⟩ := (mem_luv merkleNodeOf rsd r t v).mp hv
      simp only [Function.comp_apply,id_eq,getAnswer,rval_right]
    · intro y hy
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      obtain ⟨i,_,rfl,un⟩ := (mem_luv merkleNodeOf rsd r t v).mp hv
      rw [getAnswer]
      have count := right_unique t u.inputs u.nd u.sub i un
      rw [←hb,List.count_append] at count
      omega
#print axioms offered
end
end Alias29.Shortage.Replay
