import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 14 (k in [14]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice14 : Book := eval% buildRows [14]

theorem slice14Ok : slice14.valid := Book.valid_of_validB slice14 (by decide +kernel)

#print axioms slice14Ok
end Alias29.FastEnd
