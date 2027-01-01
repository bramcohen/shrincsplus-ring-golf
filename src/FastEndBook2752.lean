import FastEndBookSlice00
import FastEndBookSlice01
import FastEndBookSlice02
import FastEndBookSlice03
import FastEndBookSlice04
import FastEndBookSlice05
import FastEndBookSlice06
import FastEndBookSlice07
import FastEndBookSlice08
import FastEndBookSlice09
import FastEndBookSlice10
import FastEndBookSlice11
import FastEndBookSlice12
import FastEndBookSlice13
import FastEndBookSlice14
import FastEndBookSlice15
import FastEndBookSlice16
import FastEndBookSlice17
import FastEndBookSlice18
import FastEndBookSlice19

/-! Assembled book8 and bookOk over k+j ≤ 29, j ≤ 28, d < 5 (plus book029 for k=0, j=29).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd

def book8 : Book :=
  .fork 1450
    (.fork 725
      (.fork 290
        (.fork 145 slice00 slice01)
        (.fork 435 slice02 (.fork 580 slice03 slice04)))
      (.fork 1015
        (.fork 870 slice05 slice06)
        (.fork 1160 slice07 (.fork 1305 slice08 slice09))))
    (.fork 2175
      (.fork 1740
        (.fork 1595 slice10 slice11)
        (.fork 1885 slice12 (.fork 2030 slice13 slice14)))
      (.fork 2755
        (.fork 2465 slice15 slice16)
        (.fork 3045 slice17 (.fork 3480 slice18 slice19))))

theorem bookOk : book8.valid :=
  ⟨⟨⟨⟨slice00Ok, slice01Ok⟩, ⟨slice02Ok, ⟨slice03Ok, slice04Ok⟩⟩⟩,
    ⟨⟨slice05Ok, slice06Ok⟩, ⟨slice07Ok, ⟨slice08Ok, slice09Ok⟩⟩⟩⟩,
   ⟨⟨⟨slice10Ok, slice11Ok⟩, ⟨slice12Ok, ⟨slice13Ok, slice14Ok⟩⟩⟩,
    ⟨⟨slice15Ok, slice16Ok⟩, ⟨slice17Ok, ⟨slice18Ok, slice19Ok⟩⟩⟩⟩⟩

#print axioms bookOk
end Alias29.FastEnd
