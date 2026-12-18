import Uniform2754HighSourceOrbitFirstTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

def lowerArea : ℕ → ℕ
  | 29 => 909
  | 30 => 903
  | 31 => 898
  | 32 => 892
  | 33 => 886
  | 34 => 880
  | 35 => 874
  | 36 => 868
  | 37 => 861
  | 38 => 855
  | 39 => 848
  | 40 => 841
  | 41 => 834
  | 42 => 826
  | 43 => 819
  | 44 => 811
  | 45 => 804
  | 46 => 795
  | 47 => 787
  | 48 => 778
  | 49 => 769
  | 50 => 760
  | 51 => 751
  | 52 => 742
  | 53 => 732
  | 54 => 723
  | 55 => 713
  | 56 => 703
  | 57 => 693
  | 58 => 682
  | 59 => 671
  | 60 => 659
  | 61 => 648
  | 62 => 635
  | 63 => 623
  | 64 => 610
  | 65 => 596
  | 66 => 583
  | 67 => 568
  | 68 => 553
  | 69 => 538
  | 70 => 522
  | 71 => 505
  | 72 => 488
  | 73 => 469
  | _ => 0

theorem lowest : ∀ q : Fin 45, ∀ j : Fin 26,
    lowerArea (q.val+29) ≤ minArea (q.val+29) (j.val+12) := by decide +kernel

theorem prices : ∀ q : Fin 45, ∀ k : Fin 3,
    Active k (q.val+29) → tailCheck (q.val+29) 1 (lowerArea (q.val+29)) k := by
  unfold Active tailCheck
  decide +kernel

theorem longEstimate {k : Fin 3} {q j : ℕ} (a : Active k q)
    (lo : 29 ≤ q) (hi : q ≤ 73) (e : j < 26) :
    commonPrice k q * occurrenceCost (longBranch j) k q ≤ (1:ℚ)/2^20 := by
  have v := lowest ⟨q-29,by omega⟩ ⟨j,e⟩
  have w := prices ⟨q-29,by omega⟩ k
  dsimp only at v w
  rw [Nat.sub_add_cancel lo] at v w
  simpa using oneCharge k lo hi e v (w a)
#print axioms longEstimate
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
