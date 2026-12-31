import Alias29PinPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {b t u : ℕ}
 {key : X → Fin u} {w : Path} {g : Status}
def startPin (u b t : ℕ) : Status → ℚ
 | .centered => siteRate (t-4*b)
 | .pending => ((ceiling (u*2^t)-2^t/2049:ℕ):ℚ) / (2^t*((u-1:ℕ):ℚ))
 | .released a i rad mark => siteRate (t-(4*a+i+1))/prepaid rad mark
abbrev Pin := ℕ × Site
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
