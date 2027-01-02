import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 03 (k in [3]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice03 : Book := eval% buildRows [3]

theorem slice03Ok : slice03.valid := Book.valid_of_validB slice03 (by decide +kernel)

#print axioms slice03Ok
end Alias29.FastEnd
