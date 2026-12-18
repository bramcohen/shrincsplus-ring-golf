import Uniform2754HighEndpointReturnAlias
import Uniform2754HighEndpointRouteArcs
/-! The review alias weight in both forms: aliasWeight y = arcWeight 10 y / 1024, and the
alias-weighted marking count `wt c g` is the sum over c-subsets of g's tiles of their weights. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Finset
open Uniform2754.EndCoverDP.Pack

theorem sizeLog (d : ℕ) (h : d ≠ 0) : Nat.size d = Nat.log2 d + 1 := by
  apply le_antisymm
  · exact Nat.size_le.mpr ((Nat.log2_lt h).mp (Nat.lt_succ_self _))
  · exact Nat.succ_le_of_lt (Nat.lt_size.mpr (Nat.log2_self_le h))

theorem shiftPow (s : ℕ) (hs : s ≤ 10) : 1024 >>> s = 2^(10-s) := by
  rw [Nat.shiftRight_eq_div_pow,
    show (1024:ℕ) = 2^(10-s) * 2^s by rw [← pow_add, show 10-s+s = 10 by omega]; norm_num]
  exact Nat.mul_div_cancel _ (by positivity)

theorem aliasTile (y : ℤ) (y0 : 0 ≤ y) (y1 : y ≤ 1024) :
    aliasWeight y = (Uniform2754.EndCovers.arcWeight 10 y.toNat : ℚ) / 1024 := by
  have dn : (min y (1024-y)).toNat = min y.toNat (1024 - y.toNat) := by omega
  unfold aliasWeight Uniform2754.EndCovers.arcWeight
  rw [dn]
  simp only [lt_irrefl, if_false]
  generalize hD : min y.toNat (1024 - y.toNat) = D
  by_cases big : 512 ≤ D
  · rw [if_neg (by omega), if_pos big]
    simp
  · rw [if_pos (by omega), if_neg big]
    by_cases z : D = 0
    · subst z
      rw [if_pos rfl, shiftPow 1 (by norm_num)]
      norm_num [Nat.size_zero]
    · rw [if_neg z, sizeLog D z]
      have lg : Nat.log2 D < 9 := (Nat.log2_lt z).mpr (by omega)
      rw [shiftPow _ (by omega)]
      push_cast
      have key : (2:ℚ)^(8-Nat.log2 D) * 2^(1+(Nat.log2 D+1)) = 1024 := by
        rw [← pow_add, show 8-Nat.log2 D+(1+(Nat.log2 D+1)) = 10 by omega]
        norm_num
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      linarith [key]

theorem wtPowerset : ∀ (g : List Cover.Tile), g.Nodup → ∀ c : ℕ,
    wt c g = ∑ R ∈ g.toFinset.powersetCard c, ∏ τ ∈ R, tileWeight τ
  | [], _, c => by
    cases c with
    | zero => simp [wt]
    | succ c =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp [wt]
  | z :: g, hg, c => by
    have hz : z ∉ g.toFinset := by
      rw [List.mem_toFinset]; exact (List.nodup_cons.mp hg).1
    have ih := wtPowerset g (List.nodup_cons.mp hg).2
    rw [List.toFinset_cons]
    cases c with
    | zero => simp [wt, ih]
    | succ c =>
      rw [powersetCard_succ_insert hz, sum_union, sum_image, wt, ih (c+1), ih c, mul_sum]
      · congr 1
        apply sum_congr rfl
        intro A hA
        have : z ∉ A := fun m => hz ((mem_powersetCard.mp hA).1 m)
        rw [prod_insert this]
      · intro A hA B hB e
        have a : z ∉ A := fun m => hz ((mem_powersetCard.mp hA).1 m)
        have b : z ∉ B := fun m => hz ((mem_powersetCard.mp hB).1 m)
        rw [← Finset.erase_insert a, ← Finset.erase_insert b, e]
      · rw [disjoint_left]
        intro A hA hA'
        obtain ⟨B,_,rfl⟩ := mem_image.mp hA'
        exact hz ((mem_powersetCard.mp hA).1 (mem_insert_self z B))

#print axioms sizeLog
#print axioms shiftPow
#print axioms aliasTile
#print axioms wtPowerset
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
