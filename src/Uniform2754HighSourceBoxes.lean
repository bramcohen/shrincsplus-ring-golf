import Uniform2754HighSourceProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
abbrev Box (n : ℕ) := Fin n → Ticket → Prop
abbrev Boxes (n : ℕ) := Finset (Box n)
variable {n : ℕ}
def exactFamily (s : Boxes n) (P : Bucket n → Prop) :=
 (∀ b, P b ↔ ∃ H ∈ s, history H b) ∧
 (∀ b H G, H ∈ s → G ∈ s → history H b → history G b → H=G)
variable {s t : Boxes n} {P Q : Bucket n → Prop}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
