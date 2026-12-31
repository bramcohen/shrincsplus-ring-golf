import Wire2752Read
namespace Alias29.U2752.Wire
open Alias29.U2752.Verifier
set_option autoImplicit false
theorem highStart_fixed : ∀ (k : Fin 4) (j : Fin 143),
  highStart (layout k) (j.val + 1) =
   ((List.range j.val).map fun m => (fixed (m + 1)).getD 0 0).prod := by
 decide +kernel
theorem highStart_path : ∀ (k : Fin 4) (i : Fin 36),
  highStart (layout k) (144 + i.val) =
   ((List.range 143).map fun m => (fixed (m + 1)).getD 0 0).prod *
    ((List.range i.val).map fun m => (pathRow k.val).getD (4 * m) 0).prod := by
 decide +kernel
#print axioms highStart_fixed
#print axioms highStart_path
end Alias29.U2752.Wire
