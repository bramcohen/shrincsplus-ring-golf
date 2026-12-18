import TriggerBins
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

variable {q : ℕ} (x : Phys) (v : Fin q → Path) (seven : Bool)
def unitRate (s : ℕ) (j : Fin q) : ℚ :=
  if j∈oldBin x v s then 1/2 else if j∈youngBin x v s then recent s seven else dormant s
def factorAt (s : ℕ) (M : Finset (Fin q)) (j : Fin q) : ℚ :=
  if j∈M then unitRate x v seven s j else 1
def pairRate (s : ℕ) (j : Fin q) : Rate := (1,unitRate x v seven s j)

theorem factorNN (s : ℕ) (M : Finset (Fin q)) (j : Fin q) : 0 ≤ factorAt x v seven s M j := by
  have a := (oldAge s).1
  unfold factorAt unitRate recent
  split_ifs <;> norm_num
  all_goals assumption

theorem maskRate (s : ℕ) (M : Finset (Fin q)) :
    (∏ j, factorAt x v seven s M j) =
      weight (pairRate x v seven s) (eligible x v s) M := by
  simp only [factorAt,prod_ite,weight,pairRate,prod_const_one,mul_one]
  rw [show univ.filter (fun j => j∈M) = M by ext;simp]

theorem budget (s : ℕ) (hs : s<14) (h : ordinaryTarget x seven) (r : ℕ) :
    coef (pairRate x v seven s) (eligible x v s) r ≤ (state x v s).coeff q s r seven := by
  obtain ⟨n,b,c,d,e⟩ := bins x v s hs h
  let A := baseBin x v s
  let B := oldBin x v s
  let C := youngBin x v s
  let f := pairRate x v seven s
  have nd : (A.toList ++ B.toList ++ C.toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,?_⟩,nodup_toList _,?_⟩
    · intro j ha k hb eq; subst k
      exact disjoint_left.mp d (mem_toList.mp ha) (mem_toList.mp hb)
    · intro j ha k hc eq; subst k
      exact disjoint_left.mp e (mem_union.mpr ((List.mem_append.mp ha).imp mem_toList.mp mem_toList.mp))
        (mem_toList.mp hc)
  have ra (j : Fin q) (u : j∈A.toList) : f j = (1,dormant s) := by
    have z := mem_toList.mp u
    unfold f pairRate unitRate
    rw [if_neg (disjoint_left.mp d z),if_neg (disjoint_left.mp e (mem_union_left _ z))]
  have rb (j : Fin q) (u : j∈B.toList) : f j = (1,1/2) := by
    unfold f pairRate unitRate
    rw [if_pos (mem_toList.mp u)]
  have rc (j : Fin q) (u : j∈C.toList) : f j = (1,recent s seven) := by
    have z := mem_toList.mp u
    unfold f pairRate unitRate
    rw [if_neg (fun y => disjoint_left.mp e (mem_union_right _ y) z),if_pos z]
  have m := countCoef f _ nd r
  simp only [List.toFinset_append,toList_toFinset,List.map_append,repeatRate f _ _ ra,
    repeatRate f _ _ rb,repeatRate f _ _ rc,length_toList] at m
  unfold A B C at m
  rw [n,b,c] at m
  exact le_trans m.le (coeffBound x v s hs h r)

#print axioms budget
end
end Short2755.Primary.Trio.Track.Block
