import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 02 (k in [2]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice02 : Book := eval% buildRows [2]

theorem slice02Ok : slice02.valid := Book.valid_of_validB slice02 (by decide +kernel)

#print axioms slice02Ok
end Alias29.FastEnd
