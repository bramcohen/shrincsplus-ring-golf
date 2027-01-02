import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 08 (k in [8]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice08 : Book := eval% buildRows [8]

theorem slice08Ok : slice08.valid := Book.valid_of_validB slice08 (by decide +kernel)

#print axioms slice08Ok
end Alias29.FastEnd
