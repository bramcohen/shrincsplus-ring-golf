import Uniform2752LowClash
import FreshRetryRows

/-! Draft, not built. The collision event of `Uniform2752.FreshRetry.owner_loss` through the
low-bit route: one `LowJoin` of the owner row, at most `21976` selected addresses, modulus
`N ≥ 2^119`. Bound `21976^2 / 2^119 < 2^-90 ≤ 2^-80`. `N` stays abstract; no numeral `2^119` is
ever evaluated by the kernel (`norm_num` only on the real-number inequality). -/

namespace Uniform2752.OwnerLow
open ShrincsGolfCandidate.Match Uniform2752.LowClash
open Uniform2752.LowClash.LowJoin
open Uniform2752.FreshRetry
open Uniform2753.CountScreen.Rates (loss)
set_option autoImplicit false

/-- One low join with at most `21976` selected addresses clashes with probability `≤ 2^-80`. -/
theorem single_low {Ω : Type} [Fintype Ω] {N : ℕ} (j : LowJoin Ω N) (hN : 2 ^ 119 ≤ N)
    (hI : Fintype.card j.I ≤ 21976) : pr j.clash ≤ 1 / 2 ^ 80 := by
  have h := network_low_le (J := Unit) (M := fun _ => N) (fun _ => j) (fun _ => hN)
    (fun _ => 21976) (fun _ => hI)
  refine (pr_mono (fun o ho => (⟨(), ho⟩ : Uniform2752.LowClash.clash (fun _ : Unit => j) o))).trans
    (h.trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  norm_num

/-- `owner_loss` with the collision event the low clash of one join of the owner row. -/
theorem owner_loss_low {Ω : Type} [Fintype Ω] {N u : ℕ} (j : LowJoin Ω N) (hN : 2 ^ 119 ≤ N)
    (hI : Fintype.card j.I ≤ 21976) (short owner : Ω → Prop)
    (width : u = 16 ∨ u = 32 ∨ u = 64)
    (covers : ∀ ω, short ω → owner ω ∨ j.clash ω)
    (hs : pr owner ≤ Uniform2754.Shortage.bill u) :
    pr short ≤ (loss 0 : ℝ) :=
  owner_loss short owner j.clash width covers hs (single_low j hN hI)

#print axioms single_low
#print axioms owner_loss_low

end Uniform2752.OwnerLow
