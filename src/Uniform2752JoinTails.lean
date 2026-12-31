import Alias29PortNumbers
import Alias29PortNode
import Uniform2752CapCheck
import Uniform2752Search
import Mathlib.Tactic.FinCases
namespace Uniform2752.JoinTails
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Num.Cap2752
open Uniform2752.CountScreen
open Uniform2753.CountScreen (missFraction)
open Uniform2753.CountScreen.Rates
open Finset
def widths (i : Fin 3) : Vector ℕ 9 :=
 match i.val with
 | 0 => #v[898520, 10611, 2430, 1214, 448, 293, 129, 74, 64]
 | 1 => #v[1090041, 9270, 2283, 1185, 627, 344, 140, 81, 69]
 | _ => #v[1328199, 10988, 2482, 1237, 458, 293, 135, 105, 64]
def moduli (i : Fin 3) : Vector ℕ 8 :=
 match i.val with
 | 0 => #v[124, 512, 512, 128, 128, 32, 16, 16]
 | 1 => #v[78, 512, 512, 256, 131, 32, 17, 16]
 | _ => #v[90, 512, 512, 128, 120, 32, 32, 8]
abbrev Site := Σ d : Fin 8, Fin (2 ^ d.val)
structure Draw (i : Fin 3) (d : Fin 8) (Ω : Type) where
 Prefix : Type
 prefixFinite : Fintype Prefix
 prefixNonempty : Nonempty Prefix
 addresses : ℕ
 Pad : Type
 finite : Fintype Pad
 inhabited : Nonempty Pad
 split : Ω × Pad ≃ Prefix × (Fin addresses → Fin ((moduli i).get d))
 left : Prefix → Finset (Fin addresses)
 right : Prefix → Finset (Fin addresses)
variable {i : Fin 3} {d : Fin 8} {Ω : Type} [Fintype Ω]
def Draw.test (x : Draw i d Ω) (ω : Ω × x.Pad) : Prop :=
 let p := (x.split ω).1
 let n := (widths i).get d.succ
 (Disjoint (x.left p) (x.right p) ∧ n ≤ #(x.left p) ∧ n ≤ #(x.right p)) ∧
  cntS id (x.left p) (x.right p) (x.split ω).2 < (widths i).get d.castSucc
def Draw.short (x : Draw i d Ω) (ω : Ω) : Prop :=
 ∀ z, x.test (ω, z)
structure Cover (i : Fin 3) (fail : Ω → Prop) where
 sites : Finset Site
 draws : (j : sites) → Draw i j.val.1 Ω
 remainder : Ω → Prop
 remainder_le : pr remainder ≤ 1 / 2 ^ 87
 other : Ω → Prop
 other_le : pr other ≤ 1 / 2 ^ 86
 covers : ∀ ω, fail ω → ((∃ j, (draws j).short ω) ∨ remainder ω) ∨ other ω
variable {fail : Ω → Prop}
section reduction
variable {m N a : ℕ}
end reduction
end Uniform2752.JoinTails
