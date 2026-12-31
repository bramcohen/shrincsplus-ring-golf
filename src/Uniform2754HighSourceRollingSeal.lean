import Uniform2754HighSourceRollingPulse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
noncomputable section
set_option maxHeartbeats 2800000
abbrev Ledger := List (List ℕ)
def lookup : Ledger → ℕ → List ℕ
 | [],_ => []
 | x::_,0 => x
 | _::xs,n+1 => lookup xs n
def prices (y : Ledger) := seed (fun k => perRole (lookup y k))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
