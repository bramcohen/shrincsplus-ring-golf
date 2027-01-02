import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 09 (k in [9]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice09 : Book := eval% buildRows [9]

theorem slice09Ok : slice09.valid := Book.valid_of_validB slice09 (by decide +kernel)

#print axioms slice09Ok
end Alias29.FastEnd
