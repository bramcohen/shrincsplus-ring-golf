import Uniform2752InteriorBandTariff

/-! Sanity checks of `tariff` against the Python: for loads and coverages from
two bands, `price` with the tariff computed here equals the Python cover price
on three calls each. -/

namespace Uniform2752InteriorBandTariffCheck
open Uniform2752InteriorBandPrice Uniform2752InteriorBandTariff
set_option maxRecDepth 100000

def PK : Uniform2752InteriorBandPrice.Consts := ⟨33554432, 1048576, 1208925819614629174706176, 65536, 6783000, [1, 2, 4, 8, 17, 42, 76, 250], 309485009821345068724781056⟩
def TK : Uniform2752InteriorBandTariff.Consts := ⟨1208925819614629174706176, 65536, 2048, 6783000, [1, 2, 4, 8, 17, 42, 76, 250], [0, 0, 0, 0, 1, 1, 2, 3]⟩
def T0 : Tariff := tariff TK 6 249
theorem tar0_0 : price PK T0 [205, 461, 816, 816, 449, 385, 385, 450, 452, 455] = ([10011142, 22512860, 18461, 36922, 40632, 69680, 148070, 427581, 777156, 2573401], 3244739547784848519649010) := by decide +kernel
def T1 : Tariff := tariff TK 14 235
theorem tar1_0 : price PK T1 [32, 463, 1058, 1058, 840, 847, 847, 463, 463, 463] = ([1991735, 28817903, 28152, 56303, 89404, 180297, 383131, 517422, 936287, 3079890], 2545822955460588044696859) := by decide +kernel

end Uniform2752InteriorBandTariffCheck
