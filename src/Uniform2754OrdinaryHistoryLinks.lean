import Uniform2754OrdinaryHistoryDemandPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

structure Destination (k : Fin 3) (r : Ticket) (j : ℕ) where
  path : Path
  d : ℕ
  age : ℕ
  bit : Bool
  low : 2 ≤ d
  first : d ≤ 9 → bit=false ∧ Demand path (Event.path k r) (j+1+d)
  ready : age ≤ d
  valid : j+1+d ≤ 44

variable {X : Type} {k : Fin 3} {r : Ticket} {j : ℕ} (p : X → Path) (s : Fin 3)
def Pays (v : Destination k r j) (i : Fin 3) (q : ℚ) :=
  ∀ (S T : Finset X) (M : ℚ),
    Sparse p blank S (j+1+level (far s) (near s) i) M → T ⊆ S →
    (∀ l ∈ T,(firstFrame k r j).atSite (level (far s) (near s) i)
      ((p l).site (j+1+level (far s) (near s) i)) (startSite (near s) v.bit.toNat i)) →
    (∀ l ∈ T,(p l).site (j+1+v.d) = v.path.site (j+1+v.d)) →
    Sparse p blank T (j+1+v.d) (M*q)

theorem priceAt (x : Destination k r j) :
    ∃ a ∈ choices (far s) (near s) (clip x.age),∀ i,Pays p s x i (charge a i) :=
  request p k r s x.low x.bit x.first x.ready x.valid

variable {B : ℚ}

theorem oneLink (x : Destination k r j) (C : Fin 3 → ℚ)
    (h : 0 ≤ B) (le : ∀ i q,Pays p s x i q → C i ≤ B*q) :
    (∑ i,C i) ≤ B*((top (far s) (near s) [x.age]:ℚ)/2048) := by
  obtain ⟨a,ha,v⟩ := priceAt p s x
  apply le_trans (sum_le_sum (fun i _ => le i _ (v i)))
  rw [←mul_sum,←inj1,oneEq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (fee1 ⟨a,ha,le_rfl,le_rfl,le_rfl⟩)) (by norm_num)) h

theorem twoLinks (x y : Destination k r j) (C : Fin 3 → Fin 3 → ℚ)
    (h : 0 ≤ B) (le : ∀ i l,i ≠ l → ∀ q v,Pays p s x i q → Pays p s y l v →
      C i l ≤ B*(q*v)) :
    (∑ i,∑ l,if i ≠ l then C i l else 0) ≤
      B*((top (far s) (near s) [x.age,y.age]:ℚ)/2048^2) := by
  obtain ⟨a,ha,u⟩ := priceAt p s x
  obtain ⟨b,hb,v⟩ := priceAt p s y
  apply le_trans (b:=B*inj2 (charge a) (charge b))
  · unfold inj2
    simp only [mul_sum,mul_ite,mul_zero]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
    split
    · exact le _ _ (by assumption) _ _ (u i) (v l)
    exact le_rfl
  rw [twoEq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (fee2 ⟨a,ha,le_rfl,le_rfl,le_rfl⟩ ⟨b,hb,le_rfl,le_rfl,le_rfl⟩)) (by norm_num)) h

theorem threeLinks (x y z : Destination k r j) (C : Fin 3 → Fin 3 → Fin 3 → ℚ)
    (h : 0 ≤ B) (le : ∀ i l m,i ≠ l ∧ l ≠ m ∧ i ≠ m → ∀ q v w,
      Pays p s x i q → Pays p s y l v → Pays p s z m w → C i l m ≤ B*(q*v*w)) :
    (∑ i,∑ l,∑ m,if i ≠ l ∧ l ≠ m ∧ i ≠ m then C i l m else 0) ≤
      B*((top (far s) (near s) [x.age,y.age,z.age]:ℚ)/2048^3) := by
  obtain ⟨a,ha,u⟩ := priceAt p s x
  obtain ⟨b,hb,v⟩ := priceAt p s y
  obtain ⟨c,hc,w⟩ := priceAt p s z
  apply le_trans (b:=B*inj3 (charge a) (charge b) (charge c))
  · unfold inj3
    simp only [mul_sum,mul_ite,mul_zero]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => sum_le_sum fun m _ => ?_
    split
    · exact le _ _ _ (by assumption) _ _ _ (u i) (v l) (w m)
    exact le_rfl
  rw [threeEq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (fee3 ⟨a,ha,le_rfl,le_rfl,le_rfl⟩ ⟨b,hb,le_rfl,le_rfl,le_rfl⟩
      ⟨c,hc,le_rfl,le_rfl,le_rfl⟩)) (by norm_num)) h

#print axioms oneLink
#print axioms twoLinks
#print axioms threeLinks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
