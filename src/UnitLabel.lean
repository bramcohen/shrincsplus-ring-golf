import StageAlphabet
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

variable {q : ℕ} (x : Phys) (seven : Bool) (t : Fin 14) (B : Fin q → Path) (j : Fin q)
def solo (v : Path) : Fin 1 → Path := fun _ => v

theorem unitSingle :
    unitRate x B seven t j = unitRate x (solo (B j)) seven t 0 := by
  have xeq (s : ℕ) : j∈X x B s ↔ (0:Fin 1)∈X x (solo (B j)) s := by
    cases s with
    | zero => simp [X]
    | succ s =>
      rw [X,X,mem_sdiff,mem_sdiff,U,U,K,K,mem_filter,mem_filter,mem_filter,mem_filter]
      simp only [mem_univ,true_and,solo]
  have yeq (s : ℕ) : j∈Y x B s ↔ (0:Fin 1)∈Y x (solo (B j)) s := by
    cases s with
    | zero => simp [Y]
    | succ s => exact xeq s
  have zeq (s : ℕ) : j∈Z x B s ↔ (0:Fin 1)∈Z x (solo (B j)) s := by
    cases s with
    | zero => simp [Z]
    | succ s => exact yeq s
  have veq (s : ℕ) : j∈V x B s ↔ (0:Fin 1)∈V x (solo (B j)) s := by
    cases s with
    | zero => simp [V]
    | succ s =>
      rw [V,V,mem_sdiff,mem_sdiff,zeq,U,U,mem_filter,mem_filter]
      simp only [mem_univ,true_and,solo]
  have old : j∈oldBin x B t ↔ (0:Fin 1)∈oldBin x (solo (B j)) t := by
    rw [oldBin,oldBin,mem_union,mem_union,zeq,veq]
  have young : j∈youngBin x B t ↔ (0:Fin 1)∈youngBin x (solo (B j)) t := by
    unfold youngBin
    split
    · exact yeq _
    · simp
  unfold unitRate
  by_cases o : j∈oldBin x B t
  · rw [if_pos o,if_pos (old.mp o)]
  rw [if_neg o,if_neg (mt old.mpr o)]
  by_cases y : j∈youngBin x B t
  · rw [if_pos y,if_pos (young.mp y)]
  rw [if_neg y,if_neg (mt young.mpr y)]

theorem factorPos (M : Finset (Fin q)) (early : t.val<2 → M=∅) :
    0 < factorAt x B seven t M j := by
  by_cases p : t.val<2
  · simp [factorAt,early p]
  have e : 0 < dormant t := lt_of_lt_of_le (by norm_num) (minimum _ (by omega))
  unfold factorAt unitRate
  split
  · split
    · norm_num
    · split
      · rename_i k
        unfold youngBin at k
        split at k
        · unfold recent;split_ifs <;> first | omega | norm_num
        · simp at k
      · exact e
  · exact zero_lt_one

#print axioms unitSingle
#print axioms factorPos
end
end Short2755.Primary.Trio.Track.Block
