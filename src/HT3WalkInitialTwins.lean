import Top2752Scan

/-! Statement and proofs; built by the lead before landing.

The initial scan state of every shape has no repeated nodes. -/
namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
set_option autoImplicit false

theorem initial_twins : ∀ S : Shape, (St.init S).twins = false
  | .tip _ => by simp [St.init, St.twins]
  | .join _ l r => by simp [St.init, St.twins, initial_twins l, initial_twins r]

#print axioms initial_twins
end Alias29.U2752.Top
