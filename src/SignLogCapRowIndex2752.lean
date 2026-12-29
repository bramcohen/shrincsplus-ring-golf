import SignRouteOfferFrame

/-! See docs/reduction/SignLogCapProjection2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (parent)
open Uniform2752.Digest (Place)
set_option autoImplicit false
noncomputable section

def rowIndex (l : Layer) : Fin 4 := ⟨(parent l).idx,(parent l).lt⟩

def basePlace (p : Place) : Layer → Place
  | .ht2 => (0,0,0,p.2.2.2)
  | .ht1 => (0,0,p.2.2)
  | .ht0 => (0,p.2)

end
end Alias29.U2752.SignerLog.Scan.TargetStages
