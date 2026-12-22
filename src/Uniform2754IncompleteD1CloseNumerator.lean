import Uniform2754IncompleteD1StrictMoves

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def closeNumerator (r : Row) (t : ℕ) (s : State) (v : Move) :=
  let x := updated t s s.marks v
  v.weight * rankPrice t (t == r.last) (x.active ++ x.retired) * 2^(80-v.shift)

theorem closeAmount {r : Row} {t : ℕ} {s : State} {v : Move}
    (close : closing r t = true) (pos : 0 < s.center) (hi : s.center ≤ 28)
    (mem : v ∈ strictMoves r t s) :
    amount rankPrice r t s s.marks v = (closeNumerator r t s v : ℚ) / 2^128 := by
  have cap := shiftCap pos mem
  unfold amount multiplier closeNumerator
  dsimp only
  rw [if_pos close,unit,Nat.cast_pow,Nat.cast_ofNat,div_mul_div_comm,←pow_add,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc _ ((2:ℚ)^(80-v.shift)),
    ←pow_add,show 80-v.shift+(v.shift+48) = 128 by omega]

def numeratorAt (r : Row) (t : ℕ) (s y : State) :=
  ((strictMoves r t s).map fun v =>
    if target r t s s.marks v = y then closeNumerator r t s v else 0).sum

theorem closeByDestination {r : Row} {t : ℕ} {s : State}
    (close : closing r t = true) (pos : 0 < s.center) (hi : s.center ≤ 28)
    (H : Finset State) (covered : ∀ v ∈ strictMoves r t s, target r t s s.marks v ∈ H)
    (f : State → ℚ) :
    closingValue r t f s 0 =
      ∑ y ∈ H, (numeratorAt r t s y : ℚ) * ((1 / 2^128) * f y) := by
  rw [strictReward]
  unfold numeratorAt
  suffices ∀ l : List Move, (∀ v ∈ l, v ∈ strictMoves r t s) →
      (l.map (reward rankPrice r t f s s.marks)).sum =
        ∑ y ∈ H, (((l.map fun v =>
          if target r t s s.marks v = y then closeNumerator r t s v else 0).sum : ℕ) : ℚ) *
          ((1 / 2^128) * f y) from this _ (fun _ hv => hv)
  intro l
  induction l with
  | nil => simp
  | cons v vs ih =>
    intro inside
    have mem := inside v (by simp)
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul,sum_add_distrib]
    rw [ih (fun w hw => inside w (List.mem_cons_of_mem _ hw))]
    congr 1
    rw [sum_eq_single_of_mem _ (covered v mem)]
    · rw [if_pos rfl,reward,closeAmount close pos hi mem]
      ring
    · intro y _ ne
      simp only [if_neg (Ne.symm ne),Nat.cast_zero,zero_mul]

#print axioms closeByDestination
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
