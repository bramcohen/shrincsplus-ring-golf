import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 01 (k in [1]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice01 : Book := eval% buildRows [1]

theorem slice01Ok : slice01.valid := Book.valid_of_validB slice01 (by decide +kernel)

#print axioms slice01Ok
end Alias29.FastEnd
