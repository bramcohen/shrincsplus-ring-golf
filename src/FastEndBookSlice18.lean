import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 18 (k in [21, 22, 23]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice18 : Book := eval% buildRows [21, 22, 23]

theorem slice18Ok : slice18.valid := Book.valid_of_validB slice18 (by decide +kernel)

#print axioms slice18Ok
end Alias29.FastEnd
