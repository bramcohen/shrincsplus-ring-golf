import Uniform2754HighSourceBoxes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
variable {n : ℕ} {P Q : Bucket n → Prop}
structure Rule (P : Bucket n → Prop) where
 yes : Boxes n
 no : Boxes n
 pass : exactFamily yes P
 fail : exactFamily no (fun b => ¬P b)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
