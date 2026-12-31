import Uniform2754TransportMemo
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
variable {A I K S Ω : Type} [DecidableEq A] [DecidableEq K]
structure Experiment (I K S Ω : Type) where
 key : Ω → Label → I → K
 reveal : Ω → Label → I → Option Label
 control : Ω → Control I S
 initial : Ω → S
 fuel : Ω → ℕ
 accepts : Ω → S × List I → Prop
 weight : Ω → ℚ
namespace Experiment
variable (e : Experiment I K S Ω)
variable [Fintype Ω] [Fintype A]
omit [DecidableEq A] in
end Experiment
variable {J : Type}
end
end Uniform2754.Menu.Transport
