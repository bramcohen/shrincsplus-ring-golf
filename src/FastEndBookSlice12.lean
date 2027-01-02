import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 12 (k in [12]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice12 : Book := eval% buildRows [12]

theorem slice12Ok : slice12.valid := Book.valid_of_validB slice12 (by decide +kernel)

#print axioms slice12Ok
end Alias29.FastEnd
