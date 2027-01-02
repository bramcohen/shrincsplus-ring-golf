import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 04 (k in [4]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice04 : Book := eval% buildRows [4]

theorem slice04Ok : slice04.valid := Book.valid_of_validB slice04 (by decide +kernel)

#print axioms slice04Ok
end Alias29.FastEnd
