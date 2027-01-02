import ShrincsGolf.Oracle

/-! The status and transport arguments use the same address for a
one-block query and the same sentinel for longer inputs. -/

namespace Uniform2754.Compiler
open ShrincsGolf
set_option autoImplicit false

def addr (q : Query) := if q.1 = 0 then q.2.toNat else 2^512

theorem addr_of_one {q : Query} (one : q.blocks = 1) :
    q.1 = 0 ∧ addr q = q.2.toNat := by
  have tag : q.1 = 0 := Nat.succ.inj one
  exact ⟨tag,if_pos tag⟩

#print axioms addr_of_one
end Uniform2754.Compiler
