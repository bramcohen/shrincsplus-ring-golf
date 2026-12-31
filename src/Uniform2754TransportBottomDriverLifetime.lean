import Uniform2754TransportBottomDriverExact
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
 (adv : Adversary sz) (pk : PublicKey)
abbrev Play (sz : Sizes) := OracleComp (Interface sz) (Option (Forgery sz))
def restrict : Play sz → ℕ → Play sz :=
 OracleComp.construct (fun a _ => pure a) fun q _ next L =>
  match q,next with
  | .inl a,next => (Interface sz).query (.inl a) >>= fun v => next v L
  | .inr m,next => match L with
    | 0 => pure none
    | l+1 => (Interface sz).query (.inr m) >>= fun v => next v l
end
end Uniform2754.Compiler
