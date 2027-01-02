import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 16 (k in [17, 18]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice16 : Book := eval% buildRows [17, 18]

theorem slice16Ok : slice16.valid := Book.valid_of_validB slice16 (by decide +kernel)

#print axioms slice16Ok
end Alias29.FastEnd
