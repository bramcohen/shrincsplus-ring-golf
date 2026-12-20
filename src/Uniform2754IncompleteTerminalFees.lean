import Uniform2754IncompleteTerminalAverage
import Uniform2754IncompleteGuardExpand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
variable {u s : Finset (Fin n)} {B : ℕ} {e : Shape n}

def unitFee (p : ℕ → ℚ≥0 × ℚ≥0) (flag : Bool) (v : Role) : ℚ :=
  (if flag then ((p v.lag).2 : ℚ) else ((p v.lag).1 : ℚ)) / 2^v.bits.length

theorem plainFee (R : Roots) (r : ℕ) (v : Role) (ht : t+11 ≤ B) :
    fee (t+11) (B+v.lag) v.bits =
      unitFee (rates R (t+22-B) r 0) false v / 2048 := by
  have a : (rates R (t+22-B) r 0 v.lag).1 = (2:ℚ≥0)^(t+22-B-v.lag) := by
    unfold rates
    split_ifs <;> rfl
  simp only [fee,base,unitFee,Bool.false_eq_true,if_false,a,NNRat.cast_pow,NNRat.cast_ofNat,
    show 11-(B+v.lag-(t+11)) = t+22-B-v.lag by omega]
  ring

theorem taggedFee (R : Roots) (r : ℕ) (v : Role) (ht : t+11 ≤ B)
    (hr : r ≠ 0) (hv : v.lag ≤ 9) :
    fee (t+11) (B+v.lag) v.bits * lagPrice R r (t+22-B) v.lag =
      unitFee (rates R (t+22-B) r 0) true v / 2048 := by
  have a : (rates R (t+22-B) r 0 v.lag).2 = actual R (t+22-B) r v.lag := by
    rw [rates,if_pos rfl,if_neg hr]
    exact if_neg (show ¬ 9 < v.lag by omega)
  simp only [fee,base,unitFee,if_true,a,actual,marked,
    show 11-(B+v.lag-(t+11)) = t+22-B-v.lag by omega]
  change _ = ((2:ℚ)^(t+22-B-v.lag) * lagPrice R r (t+22-B) v.lag) / 2^v.bits.length / 2048
  ring

def turnCharge (p : ℕ → ℚ≥0 × ℚ≥0) (u s : Finset (Fin n)) (e : Shape n) : ℚ :=
  (1 / 2^e.1.length : ℚ) * (∏ i ∈ s \ u, unitFee p false (e.2 i)) *
    (∏ i ∈ u, unitFee p true (e.2 i))

theorem siteFactor (R : Roots) (lo : 36 ≤ B) (ht : t+11 ≤ B)
    (sub : u ⊆ s) (m : e ∈ inventory B s) :
    charge R B (t+11) u s e =
      turnCharge (rates R (t+22-B) u.card 0) u s e / 2^(11*s.card) := by
  have a := (GuardTile.admissible m).2.1
  unfold charge turnCharge
  rw [show t+11+11=t+22 by omega,←prod_sdiff sub,←mul_assoc,mul_assoc _ (∏ i ∈ u, _),
    ←prod_mul_distrib]
  have tag (i : Fin n) (hi : i ∈ u) :=
    taggedFee R u.card (e.2 i) ht (card_pos.mpr ⟨i,hi⟩).ne'
      (by have := (a i (sub hi)).1;omega)
  rw [prod_congr rfl tag]
  simp_rw [plainFee R u.card _ ht]
  rw [prod_div_distrib,prod_div_distrib,prod_const,prod_const,
    pow_mul,show (2:ℚ)^11=2048 by norm_num,
    show (2048:ℚ)^s.card = 2048^(s \ u).card * 2048^u.card by
      rw [←pow_add,card_sdiff_add_card_eq_card sub]]
  ring

#print axioms siteFactor
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
