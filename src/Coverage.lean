import Windows93
namespace Short2755.Coverage
open Windows
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 100000
structure Inputs where
 m : ℚ
 h : ℚ
 u : ℚ
 f : ℚ
 v : ℚ
 l : ℚ
def limits (m h u f v l : ℚ) : Inputs :=
 ⟨m/10^12,h/10^12,u/10^12,f/10^12,v/10^12,l/10^12⟩
end Short2755.Coverage
