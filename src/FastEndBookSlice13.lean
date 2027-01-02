import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 13 (k in [13]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice13 : Book := eval% buildRows [13]

theorem slice13Ok : slice13.valid := Book.valid_of_validB slice13 (by decide +kernel)

#print axioms slice13Ok
end Alias29.FastEnd
