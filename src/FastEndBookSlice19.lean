import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 19 (k in [24, 25, 26, 27, 28, 29]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice19 : Book := eval% buildRows [24, 25, 26, 27, 28, 29]

theorem slice19Ok : slice19.valid := Book.valid_of_validB slice19 (by decide +kernel)

#print axioms slice19Ok
end Alias29.FastEnd
