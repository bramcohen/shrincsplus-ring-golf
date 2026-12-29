import Uniform2752InteriorBandSieveMinimal

/-! The dense `minimal()` against the Python for last age `z1 = 1`: every root
number (seven first ages, three least ages) modulo three 61-bit primes. -/

namespace Uniform2752InteriorBandSieveMinimalCheck1
open Uniform2752InteriorBandSieveMinimal
set_option maxRecDepth 100000

theorem roots_1 : (List.range 7).map (fun a1 => (List.range 3).map fun e => [2305843009213693951, 2305843009213693921, 2305843009213693907].map (pick e (rootTri 1 a1) % ·)) = [[[966101407367478382, 1725743984719094446, 1769537386803275470], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [0, 0, 0]], [[982889711992162522, 756973067988038785, 391779336633913905], [0, 0, 0], [0, 0, 0]], [[1515553793195465095, 100408350511155283, 1825336283572199166], [0, 0, 0], [0, 0, 0]], [[1264911670141042246, 1427234731804720313, 54699234946640963], [0, 0, 0], [0, 0, 0]], [[2196290756973505071, 651321702148754713, 2121243495809936450], [0, 0, 0], [0, 0, 0]], [[1672419997362459377, 103353474137180544, 1035422445555278915], [0, 0, 0], [0, 0, 0]]] := by decide +kernel

end Uniform2752InteriorBandSieveMinimalCheck1
