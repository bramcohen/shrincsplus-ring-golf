import Uniform2752InteriorBandChunks

/-! One bound test for all six delayed scores. See InteriorTransportPrimitive2752.md. -/
namespace Uniform2752InteriorBandRates.Cache
open Uniform2752InteriorBandLane Uniform2752InteriorBandTransport
set_option autoImplicit false

def sixN (I : Inputs) (v : Donors) (t : Nat) :=
  let a := sel (v.getD t zero10)
  if okRow a then
    [bestN 3 col0 a,bestN 3 col1 a,bestN 3 col2 a,
      bestN 2 col3 a,bestN 2 col4 a,bestN 1 col5 a]
  else six I v t

theorem sixN_eq (I : Inputs) (v : Donors) (t : Nat) : sixN I v t = six I v t := by
  let a := sel (v.getD t zero10)
  let rs := (I.tables false).lags
  unfold sixN
  dsimp only
  split
  · rename_i h
    have good : a.length ≤ 8 ∧ a.all (fun x => decide (x < 2^32)) = true := by
      change okRow a = true at h
      simp only [okRow,Bool.and_eq_true,Nat.beq_eq] at h
      exact ⟨Nat.le_of_eq h.1,h.2⟩
    have e (k : Nat) (r : List (List Nat)) (c : List Nat) : bestN k c a = run k 8 r c a := by
      rw [bestN_eq,run,if_pos good]
    change [bestN 3 col0 a,bestN 3 col1 a,bestN 3 col2 a,
      bestN 2 col3 a,bestN 2 col4 a,bestN 1 col5 a] = _
    rw [e 3 (rs.getD 0 []) col0,e 3 (rs.getD 1 []) col1,e 3 (rs.getD 2 []) col2,
        e 2 (rs.getD 3 []) col3,e 2 (rs.getD 4 []) col4,e 1 (rs.getD 5 []) col5]
    rfl
  · rfl

#print axioms sixN_eq
end Uniform2752InteriorBandRates.Cache
