import Uniform2754SmallPinPooled
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option Elab.async false
set_option maxRecDepth 22000
variable {n t j c : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {i : Fin n}

variable (D : Traffic n)
def widthRate (u v : ℕ) : ℚ := 1 / ((2^(u+v)/2049:ℕ):ℚ)

set_option linter.constructorNameAsVariable false in
theorem wholePrice {L : List (Mark n)} {s u l : ℕ}
    (supported : D.Supported k r W)
    (pre : u ≤ 11) (post : l ≤ 11) (depth : c ≤ l) (atMid : t+1+c=s+u)
    (endp : t+1+l ≤ 44) (len : 12 ≤ u+(l-c))
    (free : ∀ a, weightedCost k r W L a ≠ 0 → LeftAt k t r c (a i) → D.Free L i s (u+(l-c)))
    (d : Bucket n) :
    (∑ x, if LeftAt k t r c x then weightedCost k r W L (update d i x) else 0) ≤
      widthRate u (l-c) * ∑ x,weightedCost k r W L (update d i x) := by
  let F := weightedCost k r W L
  have nn (x) : 0 ≤ F (update d i x) := mul_nonneg (supported.nn _) (indNN _)
  by_cases hit : ∃ a, F a ≠ 0 ∧ LeftAt k t r c (a i)
  · obtain ⟨a,ne,h⟩ := hit
    refine le_trans ?_ (D.pooled (b:=0) supported pre (by omega) atMid (by omega) len (free a ne h) d)
    apply sum_le_sum
    intro x _
    split
    · rename_i m
      obtain ⟨b,less,atx⟩ := m
      have le : (b:ℤ) < Geometry.size (11-(l-c)) :=
        lt_of_lt_of_le (show (b:ℤ) < Geometry.size c by unfold Geometry.size;exact_mod_cast less)
          (Geometry.size_mono (by omega))
      rw [if_pos (show segment k t r c 0 (l-c) x from ⟨b,Nat.zero_le _,by simpa using le,atx⟩)]
    exact ite_nonneg (nn x) le_rfl
  have pos : 0 ≤ widthRate u (l-c) := by unfold widthRate;positivity
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg pos (sum_nonneg fun x _ => nn _))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun nz =>
      hit ⟨update d i x,nz,by simpa only [update_self] using hx⟩ : F (update d i x) = 0).le
  exact le_rfl
#print axioms wholePrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
