import Uniform2754TransportBottom
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
open Uniform2754.Calls
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
def leaf (q : ℕ) := q % 4096 = 1 ∨ q % 4096 = 0 ∨ q % 4096 = 256 ∨ q % 4096 = 2304
def initial (q : ℕ) := leaf q ∨ q = 2
def upper (q : ℕ) := q = 0x3200 ∨ q = 0x0200 ∨ q = 0x1200 ∨ q = 0x2200
def destination (q : ℕ) := ∃ i : Fin 4, q % 4096 = 4 + 256*i.val
def separateClass (q : ℕ) := initial q ∨ upper q ∨ q = 3 ∨ q = 0x0600 ∨ destination q
def selector (k : Cell) := k.val % 65536
abbrev Keys (cls : ℕ → Prop) := {k : Cell // cls (selector k)}
def env (cls : ℕ → Prop) (T : Table) (i : Keys cls) := T i.val
abbrev Preparation := Draw × (Keys initial → Answer)
def prepared (T : Table) : Preparation := (draw T,env initial T)
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
