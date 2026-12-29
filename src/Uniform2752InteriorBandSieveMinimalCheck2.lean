import Uniform2752InteriorBandSieveMinimal

/-! The dense `minimal()` against the Python for last age `z1 = 2`: every root
number (seven first ages, three least ages) modulo three 61-bit primes. -/

namespace Uniform2752InteriorBandSieveMinimalCheck2
open Uniform2752InteriorBandSieveMinimal
set_option maxRecDepth 100000

theorem roots_2 : (List.range 7).map (fun a1 => (List.range 3).map fun e => [2305843009213693951, 2305843009213693921, 2305843009213693907].map (pick e (rootTri 2 a1) % ·)) = [[[0, 0, 0], [1573255449557034231, 215768739819903201, 871544751518675556], [0, 0, 0]], [[982889711992162522, 756973067988038785, 391779336633913905], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [1849785165837230175, 1544566299301873478, 1077805036655761738], [0, 0, 0]], [[0, 0, 0], [983383422190464811, 244954237823952661, 275846940092800244], [0, 0, 0]], [[0, 0, 0], [987830055763936982, 1232154010300797146, 566317208399302548], [0, 0, 0]], [[0, 0, 0], [749993420941644172, 496314855249436759, 1375083541492920645], [0, 0, 0]], [[0, 0, 0], [2006165952442346899, 793847112723360838, 2187061783535306656], [0, 0, 0]]] := by decide +kernel

end Uniform2752InteriorBandSieveMinimalCheck2
