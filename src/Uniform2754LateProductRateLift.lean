import Uniform2754LateProductRateChecked
import Uniform2754LateProductRateShare

namespace Uniform2754.LateProduct.Fast
open Alias29.FastRows
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

def CacheReads (u b : ℕ) (i : Bool) :=
  ∀ k e l t s, ∀ o, k+e+l ≤ 28 → t < 3 → s ≤ k+e+l →
    (b=0 → i=false ∧ e+l=0) →
    Raw.readRate (cache u b e l i o t) k s = K u b k e l i o t s

theorem words_of_projected {u b k d b' : ℕ} {i : Bool}
    (proj : Projected b' (source u b i) (fun a c => words u b a c i) d)
    (hd : radix b' = radix b) (hk : k+d ≤ 28) (used : b=0 → i=false ∧ d=0)
    (good : CacheReads u b i) :
    RateOK u b k d i (words u b k d i) := by
  have ok := Through.at_index proj (show k ≤ 28-d by omega)
  unfold testRow at ok
  dsimp only at ok
  obtain ⟨size,rows⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true size,?_⟩
  intro e he r hr
  have bound := List.all_eq_true.mp (List.all_eq_true.mp rows e (List.mem_range.mpr he))
    r (List.mem_range.mpr hr)
  have h := of_decide_eq_true bound
  have entry (o : Bool) (t : ℕ) (ht : t < 3) :
      Raw.readRate (source u b i d e o t) k (r/4) = K u b k e (d-e) i o t (r/4) := by
    have z := good k e (d-e) t (r/4) o (by omega) ht (by omega)
      (fun h0 => ⟨(used h0).1,by have := (used h0).2; omega⟩)
    unfold cache at z
    rwa [show e+(d-e)=d by omega] at z
  simp only [read_block _ _ _ _ (show 4*(k+d+1)-1-r < 4*(k+d+1) by omega),
    entry _ 0 (by decide),entry _ 1 (by decide),entry _ 2 (by decide),Dot.unit,hd] at h
  exact h

theorem second_unused (u k d : ℕ) : RateOK u 1 k d true 0 := by
  refine ⟨Nat.pow_pos (by decide),?_⟩
  intro e _ r _
  simp [read,count,K,second_zero,Raw.readRate]

theorem words_of_cache {u b k d : ℕ} {i : Bool}
    (hu : u=16 ∨ u=32 ∨ u=64) (hb : b < 8) (hk : k+d ≤ 28)
    (used : b=0 → i=false ∧ d=0) (good : CacheReads u b i) :
    RateOK u b k d i (words u b k d i) := by
  have hd : d ≤ 28 := by omega
  by_cases h0 : b = 0
  · subst b
    obtain ⟨rfl,rfl⟩ := used rfl
    exact words_of_projected (b':=0) (allZ.at_index le_rfl) rfl hk used good
  by_cases h1 : b = 1
  · subst b
    cases i
    · rcases hu with rfl | rfl | rfl
      · exact words_of_projected (b':=1) (allA.at_index hd) rfl hk used good
      · exact words_of_projected (b':=1) (allB.at_index hd) rfl hk used good
      · exact words_of_projected (b':=1) (allC.at_index hd) rfl hk used good
    exact second_unused _ _ _
  have rad : radix 2 = radix b := by
    unfold radix
    split_ifs <;> omega
  apply words_of_projected (b':=2) _ rad hk used good
  simp only [source,words,h0,h1,if_false]
  cases i
  · exact allD.at_index hd
  · exact allE.at_index hd

#print axioms words_of_cache
end Uniform2754.LateProduct.Fast
