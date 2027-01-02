import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 05 (k in [5]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice05 : Book := eval% buildRows [5]

theorem slice05Ok : slice05.valid := Book.valid_of_validB slice05 (by decide +kernel)

#print axioms slice05Ok
end Alias29.FastEnd
