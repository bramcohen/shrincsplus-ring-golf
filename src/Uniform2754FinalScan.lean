import Uniform2754FinalDraw
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
variable {f : Failures} (h : usable f) (t : Carry)
abbrev Cache := Finset (Fin 412) × Search.Cache
def next (s : Cache) (k : ℕ) (x : Answer) : Cache × ℕ :=
 let p := (Draw2754.read x).1
 if p.2.2 ∈ s.2 ∨ p.2.2.2 ∈ f.top \ s.1 then (s,k+1)
 else if miss h t x then
  ((s.1,if p ∈ f.leaf ∨ p.2 ∈ f.branch then s.2 else insert p.2.2 s.2),k)
 else if Draw2754.check Search.bare t x && decide (p.2.2.2 ∈ s.1) then
  ((s.1.erase p.2.2.2,s.2),k)
 else (s,k+1)
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
