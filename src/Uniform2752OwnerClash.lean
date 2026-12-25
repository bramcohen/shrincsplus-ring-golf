import FreshRetryRows
import Uniform2752NetworkClash

/-! The collision event of `Uniform2752.FreshRetry.owner_loss` as a limb clash of one join.

`owner_loss` takes an abstract `collision` event with `pr collision ≤ 1/2^80`. Here the event is the
limb clash of a `JoinClash` at limb length 119 or 120, so the bound `2^-96 ≤ 2^-80` is proved. -/

namespace Uniform2752.OwnerClash
open ShrincsGolfCandidate.Match Uniform2752.NetworkClash
open Uniform2753.CountScreen.Rates (loss)
set_option autoImplicit false

/-- The owner row loss with the collision event proved: the shortage is covered by the owner
shortage or by a limb clash of one join. -/
theorem owner_loss_clash {Ω : Type} [Fintype Ω] {l u : ℕ} (j : JoinClash Ω l)
    (hl : l = 119 ∨ l = 120) (short owner : Ω → Prop)
    (width : u = 16 ∨ u = 32 ∨ u = 64)
    (covers : ∀ ω, short ω → owner ω ∨ j.clash ω)
    (hs : pr owner ≤ Uniform2754.Shortage.bill u) :
    pr short ≤ (loss 0 : ℝ) :=
  Uniform2752.FreshRetry.owner_loss short owner j.clash width covers hs
    ((j.collision hl).trans (by norm_num))

#print axioms owner_loss_clash

end Uniform2752.OwnerClash
