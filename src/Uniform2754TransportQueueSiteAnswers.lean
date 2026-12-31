import Uniform2754TransportQueueSiteRead
import Uniform2754TransportOwner
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
 (T : Table)
def raw (r : Wire.Ring) := label (T ⟨r.packet,r.bound⟩)
def steps (p : Position) (j : Fin 2) (i : Fin 256) (d : ℕ) (v : Menu.Label) :=
 if hd : d < 7 then raw T (Wire.unary p j i ⟨d,hd⟩ (encode v)) else v
abbrev Base := Position → Fin 256 → Bool → Menu.Label
def qchain (base : Base) (k : K) (b c : Bool) : Chain Quarter where
 first n := raw T (Wire.quarter (w.pos k) (w.qi k b c) n
  (encode (base (w.pos k) (w.qi k b c) false))
  (encode (base (w.pos k) (w.qi k b c) true)))
 step := steps T (w.pos k) 1 (w.qi k b c)
def hchain (base : Base) (k : K) (b : Bool) : Chain Half where
 first p := raw T (Wire.half (w.pos k) (w.hi k b)
  (encode ((w.qchain T base k b false).atDegree 0 p.1))
  (encode ((w.qchain T base k b true).atDegree 0 p.2)))
 step := steps T (w.pos k) 0 (w.hu k b)
def saved : Output K → Menu.Label
 | .nonce k b c n => ((a k).quarters b c).first n
 | .q k b c d n => ((a k).quarters b c).atDegree d.val n
 | .pair k b p => ((a k).halves b).first p
 | .h k b d p => ((a k).halves b).atDegree d.val p
def answer (r : Read Half) := label (T ((w.build a u).cell (original (w.build a u)) r))
variable [Fintype K] [DecidableEq K]
end
end Uniform2754.Menu.Transport.QueueSite.Layout
