import Alias29CachedDefs
namespace Alias29.FastRows
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem tab816ok : tab816.valid :=
  Cache.valid_of_quad (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms tab816ok
end Alias29.FastRows
