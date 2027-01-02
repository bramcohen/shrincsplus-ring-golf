import FastEndBookCore2752

/-! Cut 2 FastEnd book slice 00 (k in [0]).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
set_option Elab.async false

def slice00 : Book := eval% buildRows [0]

theorem slice00Ok : slice00.valid := Book.valid_of_validB slice00 (by decide +kernel)

#print axioms slice00Ok
def book029 : Book := eval% build029

theorem book029Ok : book029.valid := Book.valid_of_validB book029 (by decide +kernel)

#print axioms book029Ok

end Alias29.FastEnd
