import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 15 (k in [15, 16]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice15 : Book := eval% buildRows [15, 16]

theorem slice15Ok : slice15.valid := Book.valid_of_validB slice15 (by decide +kernel)

#print axioms slice15Ok
end Alias29.FastEnd
