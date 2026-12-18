import Alias29ContactsRepair
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 9000

abbrev Point := Site × ℕ
def deck (A : Finset Site) (j : ℕ) := A ×ˢ range (2^j)
def seek (j : ℕ) (d : Point) : Site := ⟨(d.1.val * 2^j + d.2)%2049,Nat.mod_lt _ (by decide)⟩
def hits (A : Finset Site) (j : ℕ) (x : Site) := (deck A j).filter (fun d => seek j d=x)
theorem bitCancel (j : ℕ) {x y : ℕ} (e : x*2^j%2049 = y*2^j%2049) : x%2049 = y%2049 := by
  induction j with
  | zero => simpa using e
  | succ i ih =>
    apply ih
    rw [pow_succ,←Nat.mul_assoc,←Nat.mul_assoc] at e
    have a : Geometry.same (2*((x*2^i:ℕ):ℤ)) (2*((y*2^i:ℕ):ℤ)) := by
      have r := congrArg (fun z : ℕ => (z:ℤ)) e
      rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_mul,Int.natCast_mul (y*2^i) 2] at r
      unfold Geometry.same
      omega
    have r := same_of_double a
    unfold Geometry.same at r
    omega

variable (A : Finset Site) (j : ℕ)
theorem rightInj (x : Site) :
    Set.InjOn Prod.snd (↑(hits A j x) : Set Point) := by
  rintro ⟨u,m⟩ a ⟨v,n⟩ b rfl'
  change m=n at rfl'
  subst n
  have t := congrArg Fin.val ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  change (u.val*2^j+m)%2049 = (v.val*2^j+m)%2049 at t
  have h := bitCancel j (x:=u.val) (y:=v.val) (by omega)
  rw [Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] at h
  exact Prod.ext (Fin.ext h) rfl

theorem leftInj (x : Site) (hj : j ≤ 11) :
    Set.InjOn Prod.fst (↑(hits A j x) : Set Point) := by
  rintro ⟨u,m⟩ a ⟨v,n⟩ b rfl'
  change u=v at rfl'
  subst v
  have t := congrArg Fin.val ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  change (u.val*2^j+m)%2049 = (u.val*2^j+n)%2049 at t
  have l : m < 2^j := mem_range.mp (mem_product.mp (mem_filter.mp a).1).2
  have h : n < 2^j := mem_range.mp (mem_product.mp (mem_filter.mp b).1).2
  have z : 2^j ≤ 2048 := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hj
  exact Prod.ext rfl (by dsimp;omega)

theorem hitBound (x : Site) (hj : j ≤ 11) : (hits A j x).card ≤ min A.card (2^j) := by
  refine le_min (card_le_card_of_injOn Prod.fst (fun d h =>
    (mem_product.mp (mem_filter.mp h).1).1) (leftInj A j x hj)) ?_
  rw [←card_range (2^j)]
  exact card_le_card_of_injOn Prod.snd (fun d h =>
    (mem_product.mp (mem_filter.mp h).1).2) (rightInj A j x)

def demand (B : Finset Site) := (deck A j).filter (fun d => seek j d ∈ B)
theorem demandBound (B : Finset Site) (hj : j ≤ 11) :
    (demand A j B).card ≤ B.card * min A.card (2^j) := by
  have sub : demand A j B ⊆ B.biUnion (hits A j) := by
    intro d hd
    exact mem_biUnion.mpr ⟨_,(mem_filter.mp hd).2,mem_filter.mpr ⟨(mem_filter.mp hd).1,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=B) (fun x _ => hitBound A j x hj)
#print axioms demandBound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
