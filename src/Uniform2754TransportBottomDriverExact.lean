import Uniform2754TransportBottomDriverRaw
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
 (adv : Adversary sz) (pk : PublicKey)
def resolve (z : Option (Forgery sz) × SigningLog sz) : OracleComp World Bool := do
 let some v := z.1 | return false
 let forged ← liftM (checkForgery pg pk z.2 v)
 return decide z.2.WithinLifetime && forged
def after : OracleComp World Bool := do
 let some key ← liftM (pg .keygen sk) | return false
 let z ← _root_.Alias29.Contest.interact pg sk adv key
 resolve pg key z
end
end Uniform2754.Compiler
