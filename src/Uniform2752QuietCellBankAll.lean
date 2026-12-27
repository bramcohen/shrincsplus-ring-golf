import Uniform2752QuietCell7_16Bank
import Uniform2752QuietCell8_16Bank
import Uniform2752QuietCell9_16Bank
import Uniform2752QuietCell9_32Bank
import Uniform2752QuietCell10_16Bank
import Uniform2752QuietCell10_32Bank
import Uniform2752QuietCell11_16Bank
import Uniform2752QuietCell11_32Bank
import Uniform2752QuietCell12_16Bank
import Uniform2752QuietCell12_32Bank
import Uniform2752QuietCell13_16Bank
import Uniform2752QuietCell13_32Bank
import Uniform2752QuietCell14_16Bank
import Uniform2752QuietCell14_32Bank
import Uniform2752QuietCell15_16Bank
import Uniform2752QuietCell15_32Bank
import Uniform2752QuietCell16_16Bank
import Uniform2752QuietCell16_32Bank
import Uniform2752QuietCell17_16Bank
import Uniform2752QuietCell17_32Bank
import Uniform2752QuietCell18_16Bank
import Uniform2752QuietCell18_32Bank
import Uniform2752QuietCell19_16Bank
import Uniform2752QuietCell19_32Bank
import Uniform2752QuietCell20_16Bank
import Uniform2752QuietCell20_32Bank
import Uniform2752QuietCell21_16Bank
import Uniform2752QuietCell21_32Bank
import Uniform2752QuietCell22_16Bank
import Uniform2752QuietCell22_32Bank
import Uniform2752QuietCell23_16Bank
import Uniform2752QuietCell23_32Bank
import Uniform2752QuietCell24_16Bank
import Uniform2752QuietCell24_32Bank
import Uniform2752QuietCell25_16Bank
import Uniform2752QuietCell25_32Bank
import Uniform2752QuietCell26_16Bank
import Uniform2752QuietCell26_32Bank
import Uniform2752QuietCell27_16Bank

/-! Statement and proofs; built by the lead before landing.

`cell_guards_bank`: for each of the 39 Product cells `(q, u)` with a `QuietCell<q>_<u>Bank` module, the cell's guard function `G<q>_<u>` equals `bankG q`.
This collects the `G<q>_<u>_eq_bankG` lemmas of the 39 modules in one statement; each cell's `cellTableV2_<q>_<u>_G` follows from it by `exact`. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product
noncomputable section

theorem cell_guards_bank :
    Cell7_16.G7_16 = bankG 7 ∧
    Cell8_16.G8_16 = bankG 8 ∧
    Cell9_16.G9_16 = bankG 9 ∧
    Cell9_32.G9_32 = bankG 9 ∧
    Cell10_16.G10_16 = bankG 10 ∧
    Cell10_32.G10_32 = bankG 10 ∧
    Cell11_16.G11_16 = bankG 11 ∧
    Cell11_32.G11_32 = bankG 11 ∧
    Cell12_16.G12_16 = bankG 12 ∧
    Cell12_32.G12_32 = bankG 12 ∧
    Cell13_16.G13_16 = bankG 13 ∧
    Cell13_32.G13_32 = bankG 13 ∧
    Cell14_16.G14_16 = bankG 14 ∧
    Cell14_32.G14_32 = bankG 14 ∧
    Cell15_16.G15_16 = bankG 15 ∧
    Cell15_32.G15_32 = bankG 15 ∧
    Cell16_16.G16_16 = bankG 16 ∧
    Cell16_32.G16_32 = bankG 16 ∧
    Cell17_16.G17_16 = bankG 17 ∧
    Cell17_32.G17_32 = bankG 17 ∧
    Cell18_16.G18_16 = bankG 18 ∧
    Cell18_32.G18_32 = bankG 18 ∧
    Cell19_16.G19_16 = bankG 19 ∧
    Cell19_32.G19_32 = bankG 19 ∧
    Cell20_16.G20_16 = bankG 20 ∧
    Cell20_32.G20_32 = bankG 20 ∧
    Cell21_16.G21_16 = bankG 21 ∧
    Cell21_32.G21_32 = bankG 21 ∧
    Cell22_16.G22_16 = bankG 22 ∧
    Cell22_32.G22_32 = bankG 22 ∧
    Cell23_16.G23_16 = bankG 23 ∧
    Cell23_32.G23_32 = bankG 23 ∧
    Cell24_16.G24_16 = bankG 24 ∧
    Cell24_32.G24_32 = bankG 24 ∧
    Cell25_16.G25_16 = bankG 25 ∧
    Cell25_32.G25_32 = bankG 25 ∧
    Cell26_16.G26_16 = bankG 26 ∧
    Cell26_32.G26_32 = bankG 26 ∧
    Cell27_16.G27_16 = bankG 27 :=
  ⟨Cell7_16.G7_16_eq_bankG, Cell8_16.G8_16_eq_bankG, Cell9_16.G9_16_eq_bankG, Cell9_32.G9_32_eq_bankG, Cell10_16.G10_16_eq_bankG, Cell10_32.G10_32_eq_bankG, Cell11_16.G11_16_eq_bankG, Cell11_32.G11_32_eq_bankG, Cell12_16.G12_16_eq_bankG, Cell12_32.G12_32_eq_bankG, Cell13_16.G13_16_eq_bankG, Cell13_32.G13_32_eq_bankG, Cell14_16.G14_16_eq_bankG, Cell14_32.G14_32_eq_bankG, Cell15_16.G15_16_eq_bankG, Cell15_32.G15_32_eq_bankG, Cell16_16.G16_16_eq_bankG, Cell16_32.G16_32_eq_bankG, Cell17_16.G17_16_eq_bankG, Cell17_32.G17_32_eq_bankG, Cell18_16.G18_16_eq_bankG, Cell18_32.G18_32_eq_bankG, Cell19_16.G19_16_eq_bankG, Cell19_32.G19_32_eq_bankG, Cell20_16.G20_16_eq_bankG, Cell20_32.G20_32_eq_bankG, Cell21_16.G21_16_eq_bankG, Cell21_32.G21_32_eq_bankG, Cell22_16.G22_16_eq_bankG, Cell22_32.G22_32_eq_bankG, Cell23_16.G23_16_eq_bankG, Cell23_32.G23_32_eq_bankG, Cell24_16.G24_16_eq_bankG, Cell24_32.G24_32_eq_bankG, Cell25_16.G25_16_eq_bankG, Cell25_32.G25_32_eq_bankG, Cell26_16.G26_16_eq_bankG, Cell26_32.G26_32_eq_bankG, Cell27_16.G27_16_eq_bankG⟩

#print axioms cell_guards_bank
end
end Uniform2754.ChainDetailed.Product
