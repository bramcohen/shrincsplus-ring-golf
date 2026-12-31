import Uniform2754ChainWarmProofTraceBooks
namespace WarmCore
abbrev Row := Nat → Nat
abbrev Sheet := Nat → Row
abbrev Cube := Nat → Sheet
def put {α : Type} (k : Nat) (x : α) (v : Nat → α) : Nat → α := fun n =>
 if n=k then x else v n
