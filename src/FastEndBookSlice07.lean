import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 07 (k in [7]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice07 : Book := eval% buildRows [7]

theorem slice07Ok : slice07.valid := Book.valid_of_validB slice07 (by decide +kernel)

#print axioms slice07Ok
end Alias29.FastEnd
