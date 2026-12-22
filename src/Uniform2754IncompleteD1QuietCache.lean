import Uniform2754IncompleteD1QuietNumbers

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.D1.Fresh (foldNat foldNatSum)
set_option Elab.async false

def quietCacheTest (d cache : ℕ) : ℕ → Bool
  | 0 => true
  | z+1 => quietCacheTest d cache z &&
    Nat.beq (digit 160 z cache) (quietTail d 1 (z%29) (z/29) 0 0)

def quietIndex (k j : ℕ) := if j = k ∧ k ≤ 3 then j+29 else j

theorem quietEntry {d cache n : ℕ} (test : quietCacheTest d cache n = true) (z : ℕ) (hz : z < n) :
    digit 160 z cache = quietTail d 1 (z%29) (z/29) 0 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [quietCacheTest,Bool.and_eq_true,Nat.beq_eq] at test
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hz) with rfl|lt
    · exact test.2
    exact ih test.1 lt

theorem quietLookup {d cache : ℕ} (test : quietCacheTest d cache 33 = true)
    (k j : ℕ) (hj : j ≤ 28) :
    digit 160 (quietIndex k j) cache = quietTail d 1 j (quietBit 0 k 0 j) 0 0 := by
  have h : quietIndex k j < 33 := by unfold quietIndex; split <;> omega
  rw [quietEntry test _ h,quietIndex,quietBit]
  split
  · rw [show (j+29)%29 = j by omega,show (j+29)/29 = 1 by omega]
    rfl
  rw [Nat.mod_eq_of_lt (by omega : j < 29),Nat.div_eq_of_lt (by omega : j < 29)]

def cachedQuietCost (u q d cache k : ℕ) :=
  ceilDiv (foldNat (fun j => quietPaid u q k j * digit 160 (quietIndex k j) cache) (k+1))
    (2^quietExponent d * q.factorial)

def cachedQuietAudit (u q d cache data : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => cachedQuietAudit u q d cache data k &&
    Nat.beq (cachedQuietCost u q d cache k) (digit 272 k data)

theorem quietCacheSound {u q d cache data n : ℕ} (test : quietCacheTest d cache 33 = true)
    (ok : cachedQuietAudit u q d cache data n = true) (hn : n ≤ 29) :
    quietAudit u q d data n = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [cachedQuietAudit,Bool.and_eq_true] at ok
    rw [quietAudit,Bool.and_eq_true]
    refine ⟨ih ok.1 (by omega),?_⟩
    have eq : cachedQuietCost u q d cache k = quietCost u q d k := by
      rw [cachedQuietCost,quietCost,quietTotalCost,foldNatSum,foldNatSum]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [quietLookup test k j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans (by omega))]
    rw [←eq]
    exact ok.2

#print axioms quietCacheSound
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
