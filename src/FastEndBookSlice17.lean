import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 17 (k in [19, 20]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice17 : Book := eval% buildRows [19, 20]

theorem slice17Ok : slice17.valid := Book.valid_of_validB slice17 (by decide +kernel)

#print axioms slice17Ok
end Alias29.FastEnd
