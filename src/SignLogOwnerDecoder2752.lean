import SignLogOwnerKit2752

/-! See SignLogOwnerModel2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

abbrev Endpoint := Fin (2^129)

def labelDec (a : Ans) : Label :=
  ⟨a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120, by omega⟩

def menuDec (a : Ans) : Endpoint :=
  ⟨a.toNat % 2^121 + (a.extractLsb' 128 64).toNat % 131 * 2^121, by omega⟩

def widen (x : Label) : Endpoint := ⟨x.val,by have := x.isLt; omega⟩

def shrink (x : Endpoint) : Label := ⟨x.val % 2^128,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem shrink_widen (x : Label) : shrink (widen x) = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem label_mod (a : Ans) : (labelDec a).val % 2^120 = a.toNat % 2^120 := by
  unfold labelDec
  exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_mod _ _)

theorem menu_mod (a : Ans) : (menuDec a).val % 2^121 = a.toNat % 2^121 := by
  unfold menuDec
  exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_mod _ _)

theorem label_low (a b : Ans) (eq : labelDec a = labelDec b) :
    lowBits 119 a = lowBits 119 b := by
  have e := label_mod a
  rw [eq,label_mod] at e
  apply Fin.ext
  change a.toNat % 2^119 = b.toNat % 2^119
  omega

theorem menu_low (a b : Ans) (eq : menuDec a = menuDec b) :
    lowBits 119 a = lowBits 119 b := by
  have e := menu_mod a
  rw [eq,menu_mod] at e
  apply Fin.ext
  change a.toNat % 2^119 = b.toNat % 2^119
  omega

def wideDec (a : Ans) := widen (labelDec a)

theorem wide_low (a b : Ans) (eq : wideDec a = wideDec b) :
    lowBits 119 a = lowBits 119 b :=
  label_low a b (Fin.ext (congrArg (fun t : Endpoint => t.val) eq))

theorem wide_inverse (a : Ans) : widen (shrink (wideDec a)) = wideDec a := by
  rw [wideDec,shrink_widen]

def compareLow (b : ℕ) (x y : Label) : Bool := decide (x.val % 2^b = y.val % 2^b)

theorem compare_eq {b : ℕ} (hb : b ≤ 120) (a d : Ans) :
    compareLow b (labelDec a) (labelDec d) = decide (lowBits b a = lowBits b d) := by
  have eq (x : Ans) : (labelDec x).val % 2^b = (lowBits b x).val := by
    have dv := Nat.pow_dvd_pow 2 hb
    rw [← Nat.mod_mod_of_dvd (labelDec x).val dv,label_mod,Nat.mod_mod_of_dvd _ dv]
    rfl
  simp only [compareLow,eq,Fin.ext_iff]

#print axioms shrink_widen
#print axioms label_mod
#print axioms menu_mod
#print axioms label_low
#print axioms menu_low
#print axioms wide_low
#print axioms wide_inverse
#print axioms compare_eq
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
