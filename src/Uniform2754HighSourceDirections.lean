import Uniform2754HighSourceWindow
import Uniform2754HighSourceRates
import Uniform2754HighSourceTop
import Alias29ContactsDrawAll
import Alias29ContactsPairTier
import Alias29ContactsEvents
import Alias29ContactsTrace
import Mathlib.Tactic
import Alias29Balance
import Uniform2754HighSourceCut
import Alias29ContactsPairAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket Ranks)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
namespace Wide
def sample (x : Ticket) : Fin 64 × Bits 46 × Ranks :=
 (x.1.1,(fun i => Event.turn x i.val),x.2)
theorem sampleInj : Function.Injective sample := by
 intro x y e
 simp only [sample,Prod.mk.injEq] at e
 obtain ⟨o,d,r⟩ := e
 refine Prod.ext (Prod.ext o (Fin.ext ?_)) r
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases z : i < 46
 · rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
   exact congrFun d ⟨i,z⟩
 have a := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 46 ≤ i)
 rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.1.2.isLt a),
     Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.1.2.isLt a)]
def draw : Ticket ≃ Fin 64 × Bits 46 × Ranks :=
 Equiv.ofBijective sample ((Fintype.bijective_iff_injective_and_card _).mpr
  ⟨sampleInj,by simp [Bits,_root_.Alias29.Digest.Ticket,_root_.Alias29.Digest.Route]⟩)
variable {n t : ℕ}
end Wide
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
