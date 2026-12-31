import Uniform2754LateProductRateSpec
namespace Uniform2754.LateProduct.Fast
set_option maxHeartbeats 140000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024
set_option Elab.async false
abbrev Slab := Nat → Bool → Nat → Nat × Nat

def testRow (src : Slab) (A k d b : Nat) :=
  let L := 4*(k+d+1)
  let D := Dot.unit b (k+d)
  decide (A < 2^(768*((d+1)*L))) && (List.range (d+1)).all fun e =>
    let W := (A >>> (768*(e*L))) &&& (2^(768*L)-1)
    (List.range L).all fun r =>
      let v := read W (L-1-r)
      let o := decide (r%4 ≥ 2)
      let f := fun t => Raw.readRate (src e o t) k (r/4)
      decide (v ≤ 2^408 ∧ (if r%2 = 0 then f 0 else f 1 + f 2)*2^304 ≤ v*D)

theorem read_block (A e L j : Nat) (hj : j < L) :
    read ((A >>> (768*(e*L))) &&& (2^(768*L)-1)) j = read A (e*L+j) := by
  have h : L = (L-j)+j := by omega
  have eq : 2^(768*L) = 2^(768*(L-j)) * 2^(768*j) := by
    rw [← Nat.pow_add,← Nat.mul_add,← h]
  have dv : 2^768 ∣ (2:Nat)^(768*(L-j)) :=
    Nat.pow_dvd_pow _ (by omega)
  simp only [read,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  rw [eq,Nat.mul_comm (2^(768*(L-j))),Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dv,
    Nat.div_div_eq_div_mul,← Nat.pow_add,← Nat.mul_add]

theorem testRow_sound {src : Slab} {A u b k d : Nat} {i : Bool}
    (src_ok : ∀ e < d+1, ∀ o t, t < 3 → src e o t = rates u b e (d-e) i o t)
    (ok : testRow src A k d b = true) :
    RateOK u b k d i A := by
  unfold testRow at ok
  dsimp only at ok
  obtain ⟨size,rows⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true size,?_⟩
  intro e he r hr
  have bound := List.all_eq_true.mp (List.all_eq_true.mp rows e (List.mem_range.mpr he))
    r (List.mem_range.mpr hr)
  have h := of_decide_eq_true bound
  simp only [read_block _ _ _ _ (show 4*(k+d+1)-1-r < 4*(k+d+1) by omega),
    src_ok e he _ 0 (by decide),src_ok e he _ 1 (by decide),src_ok e he _ 2 (by decide)] at h
  exact ⟨h.1.trans (by decide +kernel), h.2⟩

#print axioms testRow_sound
end Uniform2754.LateProduct.Fast
