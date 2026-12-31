import Uniform2752LowTripleReplay
import Uniform2752LowTables1P1

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht1` (leaf weight 2), part 2 of 6, as a
`Uniform2752.ChildRepair.Cert`. Linear nodes have no offset (`Cert.linear` with `ks = []`, main's `fits`). Each node is checked by
`decide +kernel`; `Cert.sound` gives the `Table` of each child of the root join
`join 78 9270 1090041`: `childL`, `childR`, with `shape_eq` tying them to `ht1`. The root join
itself is priced by its root bill, not here.

These tables are proved with no hypothesis beyond `1 ≤ z` and `z * S ≤ zn`. Two assumptions remain
in the strict budget they feed (`scripts/budget2752/README.md`):
* the FS reserve 96, which bounds the extra calls per visit (open until the 2,752 signer image's
  count is known);
* `ZR` and the slot weights, kept from 2,753.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Uniform2752.ChildRepair.Low2752T1
open Uniform2752.Reuse Uniform2752.ChildRepair
private def inputLines8 : List Line := [⟨18838332586103287310, 5310481479273, 1⟩, ⟨18839690028405979240, 4998569185208, 1⟩, ⟨18841047470591332617, 4721313836672, 1⟩, ⟨18846491370151361498, 3793513171594, 1⟩, ⟨18849184029384492138, 3406191646398, 1⟩, ⟨18856323215810822167, 2626837770683, 1⟩, ⟨18861883849177231182, 2175560910846, 1⟩, ⟨18867699065818659173, 1804949157990, 1⟩, ⟨18871977528387928347, 1588865187281, 1⟩, ⟨18879389814292134383, 1289213197488, 1⟩, ⟨18884269145766827140, 1131916886761, 1⟩, ⟨18893315980641432823, 901472423659, 1⟩, ⟨18901287525997602428, 748368353597, 1⟩, ⟨18908520319759825473, 638943050328, 1⟩, ⟨18914840949526217838, 561052301228, 1⟩, ⟨18924925402710364292, 461337435445, 1⟩, ⟨18928973571449998836, 428620994634, 1⟩, ⟨18935610049831635760, 381075442280, 1⟩, ⟨18946557062096046888, 318650234486, 1⟩, ⟨18957989250707203196, 267878193077, 1⟩, ⟨18963069147222293655, 249138718898, 1⟩, ⟨18970797673836217331, 223996995706, 1⟩, ⟨18975762159580204239, 209792132975, 1⟩, ⟨18983224318150239084, 190698056359, 1⟩, ⟨18988867926823146907, 178148671669, 1⟩, ⟨18997706965025011669, 160711028970, 1⟩, ⟨19003464876022316052, 150771291098, 1⟩, ⟨19012732857072724907, 136467452945, 1⟩, ⟨19019080947151049016, 127993977688, 1⟩, ⟨19029559554850088428, 115428827858, 1⟩, ⟨19039476103298309503, 105229897913, 1⟩, ⟨19047059299480551630, 98304053783, 1⟩]

noncomputable section


noncomputable def ls8 : List Line := inputLines8
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows8 : List Row :=
  eval% (LowReplay.rows 512 131110512847676169873 inputLines8 [1, 1, 2, 2, 4, 6, 7, 8, 10, 12, 16, 25, 27, 30, 39, 44, 31, 70, 97, 90, 71, 82, 81, 115, 111, 142, 134, 198, 165, 270, 240, 152] 0 0)
noncomputable def c8 : Cert := .linear 512 1185 2283 7 0 131110512847676169873 [] ls8 (List.replicate ls8.length 131110512847676169873) rows8 c7 c7
theorem ok8 : c8.check zn 2 = true := by decide +kernel
theorem ln8 : c8.checkLines zn = true := by decide +kernel
theorem rw8 : c8.checkRows = true := by decide +kernel
theorem all8 : c8.OK zn 2 := ⟨ok8, ln8, rw8, all7, all7⟩

#print axioms ok8
#print axioms ln8
#print axioms rw8
#print axioms all8

end
end Uniform2752.ChildRepair.Low2752T1
