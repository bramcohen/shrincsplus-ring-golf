import Uniform2754IncompleteWaveRow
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
open _root_.Uniform2754.IncompleteSlots (SPoly smul)

def labeled (P : SPoly) (a b l : ℕ) : ℚ≥0 :=
  (a.factorial : ℚ≥0) * b.factorial * P (a+b) l a

theorem chooseOrder {a i : ℕ} (h : i ≤ a) :
    (a.choose i : ℚ≥0) * i.factorial * (a-i).factorial = a.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

theorem productTerm (P Q : SPoly) (a b l i k r : ℕ) (hi : i ≤ a) (hk : k ≤ b) :
    (a.choose i : ℚ≥0) * (b.choose k : ℚ≥0) *
      labeled P i k r * labeled Q (a-i) (b-k) (l-r) =
    (a.factorial : ℚ≥0) * b.factorial *
      (P (i+k) r i * Q (a+b-(i+k)) (l-r) (a-i)) := by
  unfold labeled
  rw [show a-i+(b-k) = a+b-(i+k) by omega]
  conv_rhs => rw [←chooseOrder hi,←chooseOrder hk]
  ring

def combine (P : SPoly) (Q : ℕ → SPoly) : SPoly := fun j l e =>
  ∑ t ∈ range (j+1), ∑ r ∈ range (l+1), ∑ i ∈ range (e+1),
    P t r i * Q t (j-t) (l-r) (e-i)

theorem combineLe (P : SPoly) (Q : ℕ → SPoly) (a b l : ℕ) :
    (∑ i ∈ range (a+1), ∑ k ∈ range (b+1), ∑ r ∈ range (l+1),
      (a.choose i : ℚ≥0) * (b.choose k : ℚ≥0) *
        labeled P i k r * labeled (Q (i+k)) (a-i) (b-k) (l-r)) ≤
      labeled (combine P Q) a b l := by
  let f := fun j i r => (a.factorial : ℚ≥0) * b.factorial *
    (P j r i * Q j (a+b-j) (l-r) (a-i))
  have order : labeled (combine P Q) a b l =
      ∑ i ∈ range (a+1), ∑ j ∈ range (a+b+1), ∑ r ∈ range (l+1), f j i r := by
    unfold labeled combine f
    simp_rw [mul_sum]
    rw [sum_comm (s:=range (a+1))]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [order]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  have sub : (range (b+1)).image (fun k => i+k) ⊆ range (a+b+1) := by
    intro x hx
    obtain ⟨k,m,rfl⟩ := mem_image.mp hx
    rw [mem_range] at m ⊢
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => zero_le))
  rw [sum_image (show Set.InjOn (fun k => i+k) ↑(range (b+1)) from
    fun _ _ _ _ h => Nat.add_left_cancel h)]
  refine le_of_eq (sum_congr rfl fun k hk => sum_congr rfl fun r _ => ?_)
  rw [mem_range] at hk
  exact productTerm P (Q (i+k)) a b l i k r (by omega) (by omega)

theorem productLe (P Q : SPoly) (a b l : ℕ) :
    (∑ i ∈ range (a+1), ∑ k ∈ range (b+1), ∑ r ∈ range (l+1),
      (a.choose i : ℚ≥0) * (b.choose k : ℚ≥0) *
        labeled P i k r * labeled Q (a-i) (b-k) (l-r)) ≤
      labeled (smul P Q) a b l := by
  exact combineLe P (fun _ => Q) a b l

#print axioms productLe
#print axioms combineLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
