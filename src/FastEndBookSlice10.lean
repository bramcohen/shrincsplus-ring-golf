import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 10 (k in [10]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice10 : Book := eval% buildRows [10]

theorem slice10Ok : slice10.valid := Book.valid_of_validB slice10 (by decide +kernel)

#print axioms slice10Ok
end Alias29.FastEnd
