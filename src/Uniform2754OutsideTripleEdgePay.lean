import Uniform2754OutsideTripleEdgeTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Repair Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem checkAll (b : ℕ) (hb : b < 1024) : checkRow b := by
  have aux (i : Fin 32) : checkRow (32*(b/32)+i.val) := by
    have l : b/32 ≤ 31 := by omega
    interval_cases b/32
    · exact chunk0 i
    · exact chunk1 i
    · exact chunk2 i
    · exact chunk3 i
    · exact chunk4 i
    · exact chunk5 i
    · exact chunk6 i
    · exact chunk7 i
    · exact chunk8 i
    · exact chunk9 i
    · exact chunk10 i
    · exact chunk11 i
    · exact chunk12 i
    · exact chunk13 i
    · exact chunk14 i
    · exact chunk15 i
    · exact chunk16 i
    · exact chunk17 i
    · exact chunk18 i
    · exact chunk19 i
    · exact chunk20 i
    · exact chunk21 i
    · exact chunk22 i
    · exact chunk23 i
    · exact chunk24 i
    · exact chunk25 i
    · exact chunk26 i
    · exact chunk27 i
    · exact chunk28 i
    · exact chunk29 i
    · exact chunk30 i
    · exact chunk31 i
  have z := aux ⟨b%32,by omega⟩
  simp only at z
  rwa [Nat.div_add_mod] at z

theorem entered (b : ℕ) (e : Token) (he : e ∈ tokens) (age : 4 ≤ e.1)
    (gt : b < nextPos e) (gap : skip b e ≤ 31) : e ∈ menu b := by
  obtain ⟨hi,c⟩ := (mem_tokens _).mp he
  rcases e with ⟨i,x⟩
  dsimp only at age hi c
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range'.mpr ⟨i-4,by omega,by omega⟩,List.mem_map.mpr ⟨x,List.mem_range'.mpr ⟨x-idx b i,?_,?_⟩,rfl⟩⟩
  all_goals unfold idx
  all_goals interval_cases i <;> norm_num [nextPos,reach,skip,lower,Geometry.size] at gt gap ⊢ <;> omega

def ratio : ℚ := 13/12
def price (d : ℕ) : ℚ := (coeff d:ℚ)/13^36
def rate : ℚ := 1/2048*(2050/2048)
theorem pay (b : ℕ) (hb : b < 1024) :
    base * price (1024-b) + (∑ e ∈ (menu b).toFinset, price (skip b e)*value (nextPos e)) *
      (10*rate) ≤ value b := by
  have h := checkAll b hb
  unfold checkRow at h
  have r := (Nat.add_le_add_left (Nat.mul_le_mul_left 20500
    (sumList (menu b) (due b))) (base * coeff (1024-b) * 2048^2)).trans h
  have w : (base:ℚ) * coeff (1024-b) * 2048^2 +
      20500 * ∑ e ∈ (menu b).toFinset, (coeff (skip b e):ℚ) * value (nextPos e)
      ≤ 13^36 * 2048^2 * value b := by
    unfold due at r
    exact_mod_cast r
  unfold price rate
  simp_rw [div_mul_eq_mul_div,←sum_div]
  linarith only [w]

theorem compensate (d g : ℕ) (h : d ≤ 31) (l : d ≤ g) :
    ratio^g * price d = ratio^(g-d) := by
  unfold ratio price coeff
  rw [if_pos h,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    show g=g-d+d by omega,pow_add,Nat.add_sub_cancel,div_pow (13:ℚ) 12 d,
    show (13:ℚ)^36 = 13^(36-d)*13^d by rw [←pow_add,Nat.sub_add_cancel (show d ≤ 36 by omega)]]
  field_simp

#print axioms pay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
