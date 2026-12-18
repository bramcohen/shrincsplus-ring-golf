import TinyPlan
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
attribute [local irreducible] edge lowPos lastBit

variable (x : Phys) (v : Path)

theorem lastSeen (m : ℕ) (h : m≤43) (n : ℕ) (e : memory x v m=some n) :
    n< m ∧ touch (edge v n) (edge (liftPath x) n) ∧
    ∀ k, n<k → k< m → ¬touch (edge v k) (edge (liftPath x) k) := by
  induction m with
  | zero => simp [memory] at e
  | succ m ih =>
    rw [memory] at e
    split at e
    · rename_i a
      obtain rfl := Option.some.inj e
      exact ⟨by omega,a.2,fun k l r => by omega⟩
    · rename_i a
      have z := ih (by omega) e
      refine ⟨by omega,z.2.1,?_⟩
      intro k l r
      by_cases g : k=m
      · subst k;exact fun c => a ⟨by omega,c⟩
      exact z.2.2 k l (by omega)

variable {q : ℕ} (B : Fin q → Path) (j : Fin q) (seven : Bool)

theorem oldRate (s : ℕ) :
    dormant s ≤ unitRate x B seven s j ∧ unitRate x B seven s j ≤ 1 := by
  have u := oldAge s
  unfold unitRate
  split
  · constructor
    · exact u.2
    · norm_num
  split
  · rename_i y
    unfold youngBin at y
    split at y
    · rename_i h
      rw [h]
      unfold dormant recent
      split_ifs <;> norm_num <;> omega
    · simp at y
  · exact ⟨le_rfl,u.2.trans (by norm_num)⟩

theorem departureFlag (n m s : ℕ) (h : m≤43) (lim : offset s ≤ m) (hs : s<14)
    (a : n< m) (c : touch (edge (B j) n) (edge (liftPath x) n))
    (gap : ∀ k, n<k → k< m → ¬touch (edge (B j) k) (edge (liftPath x) k))
    (age : stage n + 2 ≤ s) :
    j∈X x B (stage n+1) ∧
      (stage n+4=s → j∉U x B (stage n+3)) := by
  have z := containsStage n (by omega)
  have k : offset (stage n+2) ≤ offset s := sum_le_sum_of_subset (range_mono age)
  have u := (startIn (stage n+1) (by omega)).2.1
  constructor
  · rw [X,mem_sdiff]
    refine ⟨mem_filter.mpr ⟨mem_univ _,Or.inl ⟨n,⟨z.2.1,z.2.2,by omega⟩,c⟩⟩,?_⟩
    intro t
    have b := (mem_filter.mp t).2
    rw [active,if_pos (show stage n+1<14 by omega)] at b
    exact gap _ z.2.2 (u.trans_le (k.trans lim)) (.inl b)
  · intro e hit
    rcases (mem_filter.mp hit).2 with ⟨i,r,w⟩|p
    · have f : offset (stage n+1) ≤ offset (stage n+3) :=
        sum_le_sum_of_subset (range_mono (by omega : stage n+1 ≤ stage n+3))
      exact gap i (z.2.2.trans_le (f.trans r.1)) (r.2.1.trans_le (by rwa [e])) w
    · omega

theorem stageRate (n m s : ℕ) (h : m≤43) (lim : offset s ≤ m) (hs : s<14)
    (a : n< m) (c : touch (edge (B j) n) (edge (liftPath x) n))
    (gap : ∀ k, n<k → k< m → ¬touch (edge (B j) k) (edge (liftPath x) k)) :
    ordinaryPrice (stage n) s ≤ unitRate x B seven s j := by
  have p := oldRate x B j seven s
  rw [ordinaryPrice]
  split
  · exact (oldAge s).1.trans p.1
  split
  · have u := departureFlag x B j n m s h lim hs a c gap (by omega)
    have o : j∈oldBin x B s := by
      rw [oldBin,mem_union]
      rcases (show stage n+3=s ∨ stage n+4=s by omega) with e|e
      · left;rw [←e,Z,Y];exact u.1
      · right;rw [←e,V,Z,Y]; exact mem_sdiff.mpr ⟨u.1,u.2 e⟩
    rw [unitRate,if_pos o]
  · exact p.1

theorem contactCost (n s : ℕ) (hs : s<14) (win : rangeAt s n) :
    gapPrice s (memory x (B j) n) ≤ unitRate x B seven s j/1024 := by
  cases e : memory x (B j) n with
  | none => exact div_le_div_of_nonneg_right (oldRate x B j seven s).1 (by norm_num)
  | some m =>
    have u := lastSeen _ _ _ win.2.2.le _ e
    exact div_le_div_of_nonneg_right
      (stageRate x B j seven m n s win.2.2.le win.1 hs u.1 u.2.1 u.2.2) (by norm_num)
#print axioms contactCost
end
end Short2755.Primary.Trio.Track.Block
