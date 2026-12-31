import Uniform2754TransportHistory
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
abbrev QIndex := Wire.Position × Fin 256 × Fin 5
def quarterCell (b : Base) (i : QIndex) : Cell :=
 let r := Wire.quarter i.1 i.2.1 i.2.2 (encode (b i.1 i.2.1 false)) (encode (b i.1 i.2.1 true))
 ⟨r.packet,r.bound⟩
end
end Uniform2754.Menu.Transport.QueueSite.Layout
