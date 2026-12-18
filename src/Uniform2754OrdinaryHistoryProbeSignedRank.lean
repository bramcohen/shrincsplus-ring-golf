import Uniform2754OrdinaryHistoryProbeSignedScope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

variable {J : Type} [Fintype J] [DecidableEq J] [DecidableEq X]
variable (j0 : J) (v : J → ℚ)

def conditional (x : X) (j : J) := if x=d then (if j=j0 then 1 else 0) else v j
def tag (p : X → ℚ) (a : X × J) := p a.1 * conditional d j0 v a.1 a.2

theorem conditionalMass (tot : ∑ j,v j=1) (p : X → ℚ) (x : X) :
    ∑ j,tag d j0 v p (x,j) = p x := by
  by_cases h : x=d <;> simp [tag,conditional,h,←mul_sum,tot]
theorem tagSum (tot : ∑ j,v j=1) (p : X → ℚ) :
    ∑ a,tag d j0 v p a = ∑ x,p x := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => conditionalMass d j0 v tot p x

theorem conditionalLow (low : ∀ j,0 ≤ v j) (x : X) (j : J) :
    0 ≤ conditional d j0 v x j := by
  unfold conditional
  split_ifs <;> first | exact low j | norm_num

theorem Lift.tagged (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    {p q : X → ℚ} (e : Lift d p q) :
    Lift (d,j0) (tag d j0 v p) (tag d j0 v q) := by
  refine ⟨fun a => mul_nonneg (e.1 _) (conditionalLow d j0 v low _ _),?_,?_⟩
  · rw [tagSum d j0 v tot,tagSum d j0 v tot];exact e.2.1
  rintro ⟨x,j⟩ h
  by_cases u : x=d
  · subst x
    have t : j≠j0 := fun p => h (by rw [p])
    simp [tag,conditional,t]
  exact mul_le_mul_of_nonneg_right (e.2.2 x u) (conditionalLow d j0 v low x j)

theorem Good.tagged (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    {p : X → ℚ} {n : ℕ} (e : Good hit d n p) (dark : hit d=∅)
    {g : X × J → Finset B} (sub : ∀ x j,g (x,j) ⊆ hit x) :
    Good g (d,j0) n (tag d j0 v p) := by
  constructor
  · rintro ⟨x,j⟩ h
    by_cases u : x=d
    · subst x
      have t : j≠j0 := fun k => h (by rw [k])
      simp [tag,conditional,t]
    exact mul_nonneg (e.1 x u) (conditionalLow d j0 v low x j)
  intro S hs
  rw [Fintype.sum_prod_type]
  refine (e.2 S hs).trans (sum_le_sum ?_)
  intro x _
  split
  · rename_i h
    refine le_trans (conditionalMass d j0 v tot p x).ge (le_of_eq ?_)
    apply sum_congr rfl
    intro j _
    exact (if_pos (show ∀ q ∈ S,q ∉ g (x,j) from fun q hq hk => h q hq (sub x j hk))).symm
  rename_i h
  have u : x≠d := by intro b;subst x;simp [dark] at h
  apply sum_nonneg
  intro j _
  split
  · exact mul_nonneg (e.1 x u) (conditionalLow d j0 v low x j)
  exact le_rfl
#print axioms Good.tagged
#print axioms Lift.tagged
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
