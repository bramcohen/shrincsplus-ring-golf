import Uniform2754TransportBottomDriverAccount
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
open Short2755.Primary.RootGame.Alias29.External.Stopped
variable (z : Config) (Q : ℕ) (sk : SecretKey) (oracle : Table → Hash)
    (reward : Table → ℚ) (rest : Table → Tape (Q-2) → ℚ)

def price : ℚ :=
  ∑ T ∈ z.good, (fair (Q-2)).ev (fun d => z.expense d T + rest T d)

theorem covered (other : z.Remaining Q sk oracle reward rest) :
    (∑ T ∈ z.good, reward T) ≤ z.price Q rest := by
  have ev := z.account Q sk oracle reward rest other
  let R : ℚ := Fintype.card (Tape (Q-2))
  have pos : 0 < R := Nat.cast_pos.mpr Fintype.card_pos
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at ev
  unfold price
  simp only [fair_ev,←sum_div]
  rw [le_div_iff₀ pos,mul_comm]
  exact ev

def extra (n : ℕ) (f : Table → Tape n → ℚ) : ℚ :=
  ∑ T ∈ z.good, (fair n).ev (fun d => f T d - z.outputs d T)

theorem actual_budget (x : ℚ) (hx : Menu.c ≤ x) (lo : Short2755.Windows.floorQ ≤ x) (hi : x ≤ 1) :
    z.price Q rest ≤ cost x (Q-2) * z.good.card + z.extra (Q-2) rest := by
  have h (T) (ht : T ∈ z.good) :
      (fair (Q-2)).ev (fun d => z.expense d T + z.outputs d T) ≤ cost x (Q-2) := by
    simp only [good,successes,mem_filter,mem_univ,true_and] at ht
    obtain ⟨out,g⟩ := ht
    simp only [expense,outputs,z.get_eq T out g]
    let w := z.layout
    let a := z.menus T out g
    let u := z.study T out g
    let c := z.cfg T out g
    exact budget w a u (physicalDraw w a u T) c.1 (compile z.pg z.adv z.tp c.2)
      (gate w) (Q-2) x hx lo hi
  have bound := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_comm] at bound
  refine le_trans ?_ (add_le_add bound (le_refl (z.extra (Q-2) rest)))
  rw [extra,←sum_add_distrib]
  apply sum_le_sum
  intro T _
  rw [←Short2755.Primary.RootGame.add]
  apply Short2755.Primary.RootGame.mono
  intro d
  rw [add_assoc,add_sub_cancel]

#print axioms covered
#print axioms actual_budget
end Config
end
end Uniform2754.Compiler.Tape
