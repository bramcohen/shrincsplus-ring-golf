import Uniform2754ChainLateProofDpStay
import Uniform2754ChainLateProofDpModes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j : ℕ} {k : Fin 3}

variable (U : Finset (Sample n j)) (inj : Set.InjOn (tickets (n:=n) (j:=j)) (↑U))
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) (x : Ticket) (y : Bucket n)
    (ht : j < 46) (C : Finset (Fin n)) (eq : X = pathPrefix k x j)
    (sub : ∀ d ∈ U, X d.1 ∧ ∀ i, Y i (d.2.1 i))
    (stay : ∀ d ∈ U, ∀ i ∈ C, Event.turn (d.2.1 i) j = Event.turn d.1 j)
include inj ht eq sub stay

theorem single_final (lanes : ∀ i ∈ C, Y i = pathPrefix k (y i) j)
    (h : Hist) (live : h.live = C.card) (no : h.pending = false)
    (fee : Sample n j → ℚ) (w : ℚ) (pos : 0 ≤ w) (bound : ∀ d ∈ U, fee d ≤ w) :
    (∑ d ∈ U, fee d * atomMass d) ≤ boxMass X Y * (finalWeight j h * w) := by
  rw [terminal_weight,no,live]
  simpa only [Bool.false_eq_true,if_false,mul_one,one_div,inv_pow] using
    all_stay U inj X Y x y ht C eq sub stay lanes fee w pos bound

theorem paired_final (i q : Fin n) (ne : i ≠ q) (oi : i ∉ C) (oq : q ∉ C)
    (lanes : ∀ l ∈ insert i (insert q C), Y l = pathPrefix k (y l) j)
    (h : Hist) (live : h.live = C.card) (yes : h.pending = true)
    (fee : Sample n j → ℚ) (w : ℚ) (pos : 0 ≤ w) (a : Bool)
    (bound : ∀ d ∈ U, fee d ≤
      (paidPair a (rebated j (j/4*4) j h.flags) (Event.turn d.1 j)
        (Event.turn (d.2.1 i) j) (Event.turn (d.2.1 q) j) : ℚ) * w) :
    (∑ d ∈ U, fee d * atomMass d) ≤ boxMass X Y * (finalWeight j h * w) := by
  let r := rebated j (j/4*4) j h.flags
  refine (pair_stay U inj X Y x y ht C eq sub stay i q ne oi oq lanes fee
    (pairCost a r (fun _ => w)) (fun _ _ _ => mul_nonneg (by positivity) pos) bound).trans
      (le_of_eq ?_)
  rw [pairMean,terminal_weight,yes,if_pos rfl,live]
  change _ = boxMass X Y * (1 / 2 ^ C.card * (if r then 5/4 else 9/2) * w)
  rw [one_div,inv_pow]
  apply congrArg (boxMass X Y * ·)
  cases r <;> norm_num <;> ring

#print axioms single_final
#print axioms paired_final
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
