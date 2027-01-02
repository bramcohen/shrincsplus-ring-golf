import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 11 (k in [11]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice11 : Book := eval% buildRows [11]

theorem slice11Ok : slice11.valid := Book.valid_of_validB slice11 (by decide +kernel)

#print axioms slice11Ok
end Alias29.FastEnd
