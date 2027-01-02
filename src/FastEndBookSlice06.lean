import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 06 (k in [6]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice06 : Book := eval% buildRows [6]

theorem slice06Ok : slice06.valid := Book.valid_of_validB slice06 (by decide +kernel)

#print axioms slice06Ok
end Alias29.FastEnd
