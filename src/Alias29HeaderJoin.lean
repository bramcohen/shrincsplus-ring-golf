import Alias29HeaderPaths
import Alias29HeaderSuffix
namespace Alias29.Header.Price
open Finset Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.PhysicalRanks (mixPrice)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
variable {q u : ℕ} {p : Tapes (Fin q)} {v : Fin q → Fin (volume u)}

/-- Fresh bits through physical layer 44 determine the guard position. -/
theorem fresh (r : reads p v) (i : Fin q) (w : Fin (2^27))
    (bits : ∀ j < 27, (p.dir i (17+j)).toNat = w.val/2^(26-j)%2) :
    p.pos i 44 = endpoint (v i).val w := by
  have all : ∀ j ≤ 27, (p.pos i (17+j)).val = (2^j*(v i).val+w.val/2^(27-j))%2049 := by
    intro j hj
    induction j with
    | zero =>
      rw [readSite r i 17 (by decide),Nat.div_eq_of_lt w.isLt]
      simp
    | succ j ih =>
      rw [← Nat.add_assoc,p.follows]
      simp only [Short2755.Primary.RootGame.Alias29.step,ih (by omega),bits j (by omega)]
      rw [show 27-(j+1)=26-j by omega,show 27-j=26-j+1 by omega,
        Nat.pow_succ 2 (26-j),← Nat.div_div_eq_div_mul,pow_succ' 2 j,mul_assoc]
      omega
  apply Fin.ext
  have e := all 27 le_rfl
  rw [Nat.sub_self,pow_zero,Nat.div_one] at e
  exact e

open Classical in
def feasible {k : Fin 3} (q : ℕ) (o : Fin (16*2^k.val)) (a : Bool) : Finset (Traces k q) :=
  univ.filter (possible o a)

def priceAt (k : Fin 3) (q : ℕ) (o : Fin (16*2^k.val)) (a : Bool) (x : Site) : ℚ :=
  (∑ w ∈ feasible q o a, (∏ _i : Fin q, (1:ℚ)/volume (16*2^k.val)) *
      chargeSuffix x (fun i => (w i).val)) * (firstCount/255)

theorem price_cast (k : Fin 3) (q : ℕ) (o : Fin (16*2^k.val)) (a : Bool) (x : Site) :
    (priceAt k q o a x:ℝ) = projected o (feasible q o a) x := by
  unfold priceAt projected iid
  push_cast
  rfl

open Classical in
theorem joint (k : Fin 3) (q : ℕ) (hq : q ≤ 98) (o : Fin (16*2^k.val)) (a : Bool) (x : Site)
    (h0 : mixPrice 0 = 0) (h1 : mixPrice 1 = 2320/7282800)
    (h2 : mixPrice 2 = 398525632/51999192000)
    (h3 : mixPrice 3 = 13860051953680/371274230880000) :
    priceAt k q o a x ≤ raw k q := by
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [price_cast]
  have hu : 16*2^k.val ≤ 64 := by have hh := k.isLt;interval_cases k.val <;> decide
  exact conditional k hq o _ (2*o.val+a.toNat) x
    (fun _ hw => realize hu o a (mem_filter.mp hw).2) h0 h1 h2 h3
#print axioms joint
end
end Alias29.Header.Price
-- probe orig032 1231
