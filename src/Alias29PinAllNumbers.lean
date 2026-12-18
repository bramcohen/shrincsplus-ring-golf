import Alias29ContactsEval
namespace Short2755.Primary.RootGame.Alias29.FastPairs
set_option maxRecDepth 50000
set_option maxHeartbeats 7500000
theorem all04 : evaluate (mono 0 4) 165 = 74020914810300032 := by decide +kernel
theorem all40 : evaluate (mono 4 0) 165 = 341024534783368 := by decide +kernel
#print axioms all04
#print axioms all40
end Short2755.Primary.RootGame.Alias29.FastPairs
