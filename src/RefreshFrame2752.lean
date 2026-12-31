import RefreshWire2752
namespace Uniform2752.Refresh
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Uniform2752.Loop
open scoped Classical
noncomputable section
set_option autoImplicit false
attribute [local irreducible] message seed index stream msg footprint
variable {D : Finset Query} {s : MachineState} {m : Message} {N n : ℕ} [NeZero N]
 {Pl Out : Type} {J : Job Pl Out} {fs : History Pl}
 {x y : Env D N} {locked : Set D} {h t : Hash}
def attempt (J : Job Pl Out) (s : MachineState) (n : ℕ) (fs : History Pl)
    (x : Env D N) (h : Hash) : Decision (History Pl) :=
 let a := x.2 (pos N n)
 match J.select fs a with
 | none => .skip fs
 | some p =>
   match evalWithAnswerFn h (J.visit (nonce (baseOf s (extend D ∅ x.1)) N n) a p) with
   | .inl stage => .retry ((p,stage) :: fs)
   | .inr _ => .issue
def frame (J : Job Pl Out) (s : MachineState) (n : ℕ) (fs : History Pl)
    (locked : Set D) (x : Env D N) (o : Fresh D) :=
 let z := refresh (fun _ => locked) n x o
 attempt J s n fs z (prefixHash s n z)
omit [NeZero N] in
end
end Uniform2752.Refresh
