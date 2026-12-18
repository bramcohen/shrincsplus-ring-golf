import Uniform2754HighSourceOrbitCapped
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {n : ℕ} (k : Fin 3) (i m : ℕ) (y : Ticket) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (W : J → LateBook k i y n) (early : i<8)

def cappedSupply := ∀ x s b v z,¬many k y (n-3) m (orbitLeftover b) → 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
    ∃ F : J → Parts,
      detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤
        ∑ j,partialSum k i y (latePackage k i y (W j) early) (F j) ∧
      ∀ j,availableRoutes s k y i (W j).u (W j).C (signedRoutes k i y hi (W j) x v z) x (orbitLeftover b) (F j)

def cappedAssemble (routes : cappedSupply k i m y hn hi W early) :
    Capped.Producer k i m hn hi y (fun j => latePackage k i y (W j) early) where
  fees := fun j x v => bookedSide (x 2) k i hi y (W j).u (W j).C (lateChoice k i y (W j) x) v
  nn := by
    intro j x v z a d s e g l b
    exact mul_nonneg (indPos _) ((W j).nn x _ a d s e g l (orbitLeftover b))
  weight := fun j x => paired (x 2) k i hi y (W j).u (W j).C (lateChoice k i y (W j) x)
  supply := by
    intro x s b v z small h
    obtain ⟨F,p,q⟩ := routes x s b v z small h
    refine ⟨F,p,?_⟩
    intro j
    exact (activeBill k i hn hi y early s x b v z h (W j).u (W j).C
      (signedRoutes k i y hi (W j) x v) (F j)).mpr (q j)
def singleWitness := ∀ x s b v z,¬many k y (n-3) m (orbitLeftover b) → 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
  ∃ (j : J) (a d : ℕ),a+d≤(W j).u.total ∧
    ∃ o : Owners (tight s (firstFrame k y i) k (i+1)) (W j).u.lag,
      contacts o x ∧ supplied o ((W j).C a d s (layout o.labels))
        (signedRoutes k i y hi (W j) x v z a d s (layout o.labels)) (orbitLeftover b) 1

theorem fromSingle (live : singleWitness k i m y hn hi W) : cappedSupply k i m y hn hi W early := by
  intro x s b v z small h
  obtain ⟨j,a,d,r,o,c,p⟩ := live x s b v z small h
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
#print axioms fromSingle
#print axioms cappedAssemble
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000
variable {n : ℕ} (k : Fin 3) (i m : ℕ) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (W : ∀ y,J → LateBook k i y n)

theorem cappedQuote {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (live : ∀ y,singleWitness k i m y hn hi (W y))
    (U : J → Joint.Query) (L : J → List Rolling.Step) (H c : J → ℕ)
    (sameU : ∀ y j,(W y j).u=U j)
    (sameC : ∀ y j,(W y j).c=c j)
    (sameG : ∀ y j,(W y j).grid=dualGrid (L j) (H j) (c j))
    (ok : ∀ j,(U j).grant.ok)
    (p : J → ℕ → ℚ) (ceil : ∀ j f,avg (fun y => quote k i y n (c j) f) ≤ p j f) :
    occurrenceCost (selectedThree i h hh) k n ≤
      Load.unitCap k * (Capped.cutoff n m + 2*∑ j,score (U j) (p j) (dualGrid (L j) (H j) (c j))) := by
  have b := Capped.dualScore k i m hn hi (fun y j => latePackage k i y (W y j) early)
    hh lo early (fun y => cappedAssemble k i m y hn hi (W y) early
     (fromSingle k i m y hn hi (W y) early (live y))) U L H c sameU sameG ok
     (fun j f => 2*p j f) (by
       intro j f
       change avg (fun y => 2*quote k i y n (W y j).c f) ≤ 2*p j f
       simp_rw [sameC,avgMultiple]
       exact mul_le_mul_of_nonneg_left (ceil j f) (by norm_num))
  refine b.trans (le_of_eq ?_)
  apply congrArg (Load.unitCap k * ·)
  apply congrArg (Capped.cutoff n m + ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold score
  rw [mul_sum]
  exact sum_congr rfl fun f _ => mul_assoc _ _ _
#print axioms cappedQuote
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
