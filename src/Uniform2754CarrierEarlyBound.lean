import Uniform2754CarrierEarlyGroups
import Uniform2754CarrierEarlyTriangle

/-! Common projection statement for the four early dates. The physical
obligation at each center count is the corresponding capped subtotal. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Early
open Finset _root_.Uniform2754.CarrierEarly
noncomputable section
set_option maxHeartbeats 1800000

def center (d H : ℕ) (T : Table) (i h : ℕ) :=
  if d=32 then line T i h else if d=28 then triangle T i h else groups T i h H

def Caps (d H : ℕ) (T : Table) (cs : List ℕ) :=
  ∀ i h, i+h ≤ H → center d H T i h ≤ (amount (cs[i+h]?.getD 0) i : ℚ) / 2^144

def Support (d : ℕ) (T : Table) :=
  (d=32 → ∀ z, T z ≠ 0 → ∃ i a b, z = Census.mk i a b 0 0) ∧
  (d=28 → ∀ z, T z ≠ 0 → ∃ i a b c, z = Census.mk i a b c 0)

theorem bound (d H : ℕ) (cs nums : List ℕ) (T : Table) (Z : Finset Census) (q : ℕ)
    (support : Support d T) (caps : Caps d H T cs) (hq : q ≤ H)
    (slice : ∀ z, z ∈ Z ↔ z.load=q)
    (checked : subtotal cs q ≤ (nums[q]?.getD 0 : ℚ) / 2^107) :
    (∑ z ∈ Z, T z / (z.centers.factorial : ℚ)) ≤ (nums[q]?.getD 0 : ℚ) / 2^107 := by
  refine (project Z T q cs (fun z => (slice z).mp) ?_).trans checked
  intro i hi
  have pay := caps i (q-i) (by omega)
  rw [Nat.add_sub_of_le hi] at pay
  refine le_trans (le_of_eq ?_) pay
  unfold center
  split
  · rename_i h
    have prior := support.1 h
    rw [triangle_eq Z T q i hi slice ?_,line_eq T i _ prior]
    intro z hz
    obtain ⟨j,a,b,eq⟩ := prior z hz
    exact ⟨j,a,b,0,eq⟩
  · split
    · rename_i h
      exact triangle_eq Z T q i hi slice (support.2 h)
    · exact groups_eq T Z q i H hi hq slice

#print axioms bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Early
