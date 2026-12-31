import Alias29ContactsEvents
namespace Short2755.Primary.RootGame.Alias29.Reentry
set_option autoImplicit false
theorem step_val (x : Site) (b : Bool) : (step x b).val = (2 * x.val + b.toNat) % 2049 := rfl
theorem emit_silent_iff (x y : Site) (b c : Bool) :
  emit x b y c = .silent ↔
   (x ≠ y ∧ step x b ≠ step y c ∧ step x b ≠ step y (!c) ∧ step x (!b) ≠ step y (!c)) := by
 unfold emit
 split_ifs <;> simp_all
#print axioms step_val
#print axioms emit_silent_iff
end Short2755.Primary.RootGame.Alias29.Reentry
