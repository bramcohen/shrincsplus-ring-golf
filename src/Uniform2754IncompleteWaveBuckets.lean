import Uniform2754IncompleteWaveNeed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (Weight)
open _root_.Uniform2754.IncompleteSlots.Policy (Stock width)

def bandWeight (inner : Bool) (i J : ℕ) (tail : ℤ) (d : ℕ) : Weight :=
  ⟨1024 / 2^d - grantEach J, 1 + 2^(d-1-inner.toNat),
    3 * 2^((d:ℤ)+1+tail).toNat, decide (i+d ≤ 4)⟩

def poolAt (v : Fin n → ℕ) (A : Finset (Fin n)) (d : ℕ) :=
  A.filter fun a => v a = d

def buckets (v : Fin n → ℕ) (A : Finset (Fin n)) (w : ℕ → Weight) : ℕ → ℕ → Stock
  | _, 0 => []
  | d, m+1 => (w d,(poolAt v A d).card)::buckets v A w (d+1) m

theorem bucketSum (v : Fin n → ℕ) (A : Finset (Fin n)) (w : ℕ → Weight) (d m : ℕ)
    (g : Weight → ℕ) :
    ((buckets v A w d m).map fun z => g z.1 * z.2).sum =
      ∑ a ∈ A, if d ≤ v a ∧ v a < d+m then g (w (v a)) else 0 := by
  induction m generalizing d with
  | zero => simp [buckets,show ∀ x, ¬ (d ≤ x ∧ x < d) by omega]
  | succ m ih =>
    rw [buckets,List.map_cons,List.sum_cons,ih]
    have eq : g (w d) * (poolAt v A d).card = ∑ a ∈ A, if v a = d then g (w d) else 0 := by
      rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
      rfl
    rw [eq,←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases h : v a = d
    · simp [h]
    split_ifs <;> omega

theorem bucketNames (v : Fin n → ℕ) (A : Finset (Fin n)) (w : ℕ → Weight) (d m : ℕ) :
    _root_.Uniform2754.IncompleteSlots.Policy.names (buckets v A w d m) ≤ A.card := by
  have eq := bucketSum v A w d m (fun _ => 1)
  simp only [one_mul,←sum_filter,sum_const,smul_eq_mul,mul_one] at eq
  exact eq.le.trans (card_filter_le ..)

#print axioms bucketNames
#print axioms bucketSum
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
