import Uniform2754CallsTrace
import Mathlib.Data.Nat.Notation

/-! The result of a physical selector, shared by execution and the frame law. -/
set_option autoImplicit false
namespace Uniform2752.PhysPlan
open Uniform2754.Calls (Width)

/-- What one digest does. -/
inductive Kind
  | skip
  | fresh (w : Width)
  | shared (i : ℕ) (w : Width)

end Uniform2752.PhysPlan
