import Uniform2754ChainPrefixProofBranch
import Uniform2754ChainPrefixProofNatGrid
import Uniform2754ChainPrefixProofJoint
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed


namespace Packed
open _root_.Alias29.Radix





def checks (u n s : ℕ) (b : Fin 11) (Q : ℕ → Table) (B : ℕ → Pool) (C : Coarse.Cuts) :=
  (∀ a, a < b.val → ∀ i j (w : Window), w.k+w.x+w.y+w.z ≤ n →
    let cut := C a i j w
    low u a n w i j (Q (a+1)) cut + high u a n w.k (w.x+w.y+w.z) i j (B (a+1)) cut ≤
      scale u a n 1 * Q a i j w) ∧
  (∀ a, a < b.val → ∀ i j k r, k+r ≤ n →
    high u a n k r i j (B (a+1)) 0 ≤ scale u a n 1 * B a i j k r) ∧ 0 < s

theorem denPos {u : ℕ} (hu : Width u) (b : ℕ) : 0 < den u b := by
  rcases hu with rfl|rfl|rfl <;> unfold den <;> split_ifs <;> decide

theorem comparison {u b n s x y : ℕ} (hd : 0 < den u b)
    (ok : x ≤ scale u b n 1 * y) :
    (x:ℚ)/scale u b n s ≤ (y:ℚ)/s := by
  have pos := (limits b).1
  have p : (0:ℚ) < (scale u b n 1:ℚ) := by unfold scale denominator;positivity
  have eq : scale u b n s = scale u b n 1*s := by simp [scale,mul_assoc]
  rw [eq,Nat.cast_mul,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ p,mul_comm]
  exact_mod_cast ok

theorem realize {u n s : ℕ} {b : Fin 11} (hu : Width u) (Q : ℕ → Table)
    (B : ℕ → Pool) (C : Coarse.Cuts) (h : checks u n s b Q B C) :
    Coarse.Detailed u n b (fun a => decode s (Q a)) (fun a => unpackPool s (B a)) C ∧
    Coarse.Pooled u n b (fun a => unpackPool s (B a)) := by
  constructor
  · intro a ha i j w hw
    dsimp only
    rw [lowEq _ _ _ _ _ _ _ _ _ (denPos hu a) hw,
        highEq _ _ _ _ _ _ _ _ _ _ (denPos hu a) (by omega),←add_div,←Nat.cast_add]
    exact comparison (denPos hu a) (h.1 a ha i j w hw)
  intro a ha i j k r hr
  have eq := highEq u a n k r s i j (B (a+1)) 0 (denPos hu a) hr
  have nil (F : ℕ → ℕ → ℚ) : Coarse.fromCut 0 F = F := by
    funext x y;simp [Coarse.fromCut]
  rw [nil] at eq
  exact eq.trans_le (comparison (denPos hu a) (h.2.1 a ha i j k r hr))

#print axioms realize
end Packed
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
