import Alias29ContactsPairCharged
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
abbrev Bill := Bool → Bool → Window → ℕ
def bill (s : ℕ) (B : Bill) : Scalar := fun i j w => (B i j w:ℚ) / s
def invoice (m : Mask) (P T : ℕ) (F : ℕ → ℕ) :=
  if m.Nonempty then (P+T)*F 2 else 8*T*F 0 + 4*(P-T)*F 1

theorem invoiceEq (m : Mask) (P T s : ℕ) (F : ℕ → ℕ) :
    allocation m P T (fun a => (F a:ℚ)/s) = (invoice m P T F:ℚ)/s := by
  unfold allocation invoice
  split <;> simp only [Nat.cast_add,Nat.cast_mul]
  all_goals simp only [Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc]

def subtotal (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (B : Bill) (coarse : Bool) :=
  ∑ d : Mask, let m := needMask i d
    ∑ t ∈ range (populationSize w.k n+1),
      invoice m (coefficient u b w.k n m d coarse false t) (coefficient u b w.k n m d coarse true t)
        (fun a => B (pending d) (paid j d) (advanceWindow w q (populationSize w.k n) t a))

def costUnit (b r : ℕ) := 8*(16*radix b)^(r+1)
theorem unitCast (b k : ℕ) (n : Bool → ℕ) :
    8*commonUnit b k n = (costUnit b (populationSize k n):ℚ) := by
  simp only [commonUnit,costUnit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_pow]
  ring

theorem invoiceUpper (u b q s : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (B : Bill) (coarse : Bool) :
    shared u b q w i j n (bill s B) ≤ (subtotal u b q w i j n B coarse:ℚ) /
      (costUnit b (populationSize w.k n):ℚ) / s := by
  simp only [shared,subtotal,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro d _
  let V (a t : ℕ) := bill s B (pending d) (paid j d) (advanceWindow w q (populationSize w.k n) t a)
  apply le_trans (envelopeUpper u b w.k n (needMask i d) d coarse V (by intro a t;unfold V bill;positivity))
  simp only [envelope,tagged,V,bill,invoiceEq,unitCast,sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  ring
#print axioms invoiceUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
