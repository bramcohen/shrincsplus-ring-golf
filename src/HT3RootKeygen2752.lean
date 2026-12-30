import HT3RootReturn2752
import Images2752

/-! In keygen the three one-block calls use the selected pair, or two
zero nodes when the root scan exhausts its lists. The allowance of
94 ordinary cycles after the link return excludes the final ECALL. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (First NoRows)
open TopBatch (prepared)
open Alias29.Images.Pk (root)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

variable {s t : MachineState} {m n i j : Nat}

theorem success_le (first : First s m n i j) : successCost n i j ≤ (8*n+6)*m+15 := by
  have le := Nat.mul_le_mul_left (8*n+6) (show i+1 ≤ m from first.left)
  rw [Nat.mul_succ] at le
  have := first.right
  unfold successCost TopCombine.pairCost
  omega

private theorem prefix_path {pk : OracleComp HashSpec PublicKey} {k w : Nat}
    (front : Steps Keygen.Image2752.image s k k t) (last : Keygen.FinalPath images2752 t pk 3 w) :
    Keygen.FinalPath images2752 s pk 3 (k+w) := by
  cases last with
  | hash st le op mode args input one next =>
    refine .hash (front.trans st) (Nat.add_le_add_left le _) op mode args input one ?_
    simpa only [Nat.add_sub_add_left] using next

theorem keygen_hit (h : Ready s 0x1148 0x1020 m n)
    (first : First (prepared s) m n i j) (al : Aligned s i j) :
    (∃ t, Steps Keygen.Image2752.image s (successCost n i j) (successCost n i j) t ∧
      Accepted s t 0x1020 m n i j) ∧
    Keygen.FinalPath images2752 s (root (TopCall.pair (chosen s i j))) 3 (successCost n i j+94) := by
  obtain ⟨t,run,out⟩ := accept TopBatch.keygen_batch TopCall.keygen h first al
  exact ⟨⟨t,run,out⟩,prefix_path run
    (Keygen.Image2752.finish (images2752.image .sign) Verifier.image t _ out.pc out.limbs)⟩

theorem keygen_miss (h : Ready s 0x1148 0x1020 m n) (none : NoRows (prepared s) m n) :
    (∃ t, Steps Keygen.Image2752.image s (missCost m n) (missCost m n) t ∧
      Returned s t 0x1020 0 (0,0)) ∧
    Keygen.FinalPath images2752 s (root (0,0)) 3 (missCost m n+94) := by
  obtain ⟨t,run,out⟩ := miss TopBatch.keygen_batch TopCall.keygen h none
  exact ⟨⟨t,run,out⟩,prefix_path run
    (Keygen.Image2752.finish (images2752.image .sign) Verifier.image t _ out.pc out.limbs)⟩

/-- The input words alone determine which root packet is used. -/
theorem keygen (h : Ready s 0x1148 0x1020 m n)
    (align : ∀ i j, First (prepared s) m n i j → Aligned s i j) :
    (NoRows (prepared s) m n ∧
      Keygen.FinalPath images2752 s (root (0,0)) 3 (missCost m n+94)) ∨
    ∃ i j, First (prepared s) m n i j ∧ successCost n i j ≤ (8*n+6)*m+15 ∧
      Keygen.FinalPath images2752 s (root (TopCall.pair (chosen s i j))) 3 (successCost n i j+94) := by
  rcases TopCombine.choose (prepared s) m n with none|⟨i,j,hit⟩
  · exact .inl ⟨none,(keygen_miss h none).2⟩
  · exact .inr ⟨i,j,hit,success_le hit,(keygen_hit h hit (align i j hit)).2⟩

#print axioms keygen_hit
#print axioms keygen_miss
#print axioms keygen
end Alias29.U2752.HT3.Root
