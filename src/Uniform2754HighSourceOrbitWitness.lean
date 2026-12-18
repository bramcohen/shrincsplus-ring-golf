import Uniform2754HighSourceOrbitValidate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (W : J → LateBook k i y n) (early : i<8)

def witness := ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
  ∃ (j : J) (a d : ℕ),a+d≤(W j).u.total ∧
    ∃ o : Owners (tight s (firstFrame k y i) k (i+1)) (W j).u.lag,
      contacts o x ∧ supplied o ((W j).C a d s (layout o.labels))
        (signedRoutes k i y hi (W j) x v z a d s (layout o.labels)) (orbitLeftover b) 1

theorem fromWitness (live : witness k i y hn hi W) : lateSupply k i y hn hi W early := by
  intro x s b v z h
  obtain ⟨j,a,d,r,o,c,p⟩ := live x s b v z h
  let e := layout o.labels
  let costs : J → Parts := fun l A D E => Masks.ind (l=j ∧ A=a ∧ D=d ∧ E=e)
  refine ⟨costs,?_,?_⟩
  · have upper : detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤ 1 := by
      unfold detached Masks.ind
      dsimp only
      split_ifs <;> norm_num
    refine upper.trans ?_
    unfold partialSum
    refine le_trans ?_ (single_le_sum (fun l _ => sum_nonneg fun A _ =>
      sum_nonneg fun D _ => sum_nonneg fun E _ => indPos _) (mem_univ j))
    refine le_trans ?_ (single_le_sum (fun A _ => sum_nonneg fun D _ =>
      sum_nonneg fun E _ => indPos _) (mem_range.mpr (by omega : a<(W j).u.total+1)))
    refine le_trans ?_ (single_le_sum (fun D _ => sum_nonneg fun E _ =>
      indPos _) (mem_range.mpr (by omega : d<(W j).u.total-a+1)))
    refine le_trans ?_ (single_le_sum (fun E _ => indPos _)
      (List.mem_toFinset.mpr (arrange o.labels).1))
    simp [costs,Masks.ind,e]
  intro l A D _ E _ pos
  have eq : l=j ∧ A=a ∧ D=d ∧ E=e := by
    by_contra m
    simp [costs,Masks.ind,m] at pos
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  refine ⟨o,rfl,c,?_⟩
  simpa only [costs,Masks.ind,if_true,and_self] using p
#print axioms fromWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
