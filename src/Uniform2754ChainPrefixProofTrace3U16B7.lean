import Uniform2754ChainPrefixProofSplitTicket
import Uniform2754ChainPrefixProofTrace3U16Pages
import Uniform2754ChainPrefixProofDeckB4N3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U16
set_option maxHeartbeats 150000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 500000
set_option Elab.async false
noncomputable section
private def computed7 := pad (advance 16 7 3 Block4N3.table cuts (raisePage (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.meetPage 16 3 terminals partials))) 12
private theorem slice7x0 : accept (computed7) ((main 7).1.take 10) ((main 7).2.take 10) = true := by decide +kernel
private theorem slice7x10 : accept (computed7) (((main 7).1.drop 10).take 10) (((main 7).2.drop 10).take 10) = true := by decide +kernel
private theorem slice7x20 : accept (computed7) ((((main 7).1.drop 10).drop 10).take 10) ((((main 7).2.drop 10).drop 10).take 10) = true := by decide +kernel
private theorem slice7x30 : accept (computed7) (((((main 7).1.drop 10).drop 10).drop 10).take 10) (((((main 7).2.drop 10).drop 10).drop 10).take 10) = true := by decide +kernel
private theorem slice7x40 : accept (computed7) ((((((main 7).1.drop 10).drop 10).drop 10).drop 10).take 10) ((((((main 7).2.drop 10).drop 10).drop 10).drop 10).take 10) = true := by decide +kernel
private theorem slice7x50 : accept (computed7) (((((((main 7).1.drop 10).drop 10).drop 10).drop 10).drop 10).take 10) (((((((main 7).2.drop 10).drop 10).drop 10).drop 10).drop 10).take 10) = true := by decide +kernel
private theorem slice7x60 : accept (computed7) ((((((((main 7).1.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) ((((((((main 7).2.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) = true := by decide +kernel
private theorem slice7x70 : accept (computed7) (((((((((main 7).1.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) (((((((((main 7).2.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) = true := by decide +kernel
private theorem slice7x80 : accept (computed7) ((((((((((main 7).1.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) ((((((((((main 7).2.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) = true := by decide +kernel
private theorem slice7x90 : accept (computed7) (((((((((((main 7).1.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) (((((((((((main 7).2.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) = true := by decide +kernel
private theorem slice7x100 : accept (computed7) ((((((((((((main 7).1.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) ((((((((((((main 7).2.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) = true := by decide +kernel
private theorem slice7x110 : accept (computed7) (((((((((((((main 7).1.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) (((((((((((((main 7).2.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10) = true := by decide +kernel
private theorem slice7x120 : accept (computed7) (((((((((((((main 7).1.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10) (((((((((((((main 7).2.drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10) = true := by decide +kernel
theorem pass7 : ticket 16 3 (fun _ => Block4N3.table) cuts main (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.meetPage 16 3 terminals partials) 12 7 = true := by
  change accept computed7 (main 7).1 (main 7).2 = true
  exact (joinAt 10 slice7x0 (joinAt 10 slice7x10 (joinAt 10 slice7x20 (joinAt 10 slice7x30 (joinAt 10 slice7x40 (joinAt 10 slice7x50 (joinAt 10 slice7x60 (joinAt 10 slice7x70 (joinAt 10 slice7x80 (joinAt 10 slice7x90 (joinAt 10 slice7x100 (joinAt 10 slice7x110 slice7x120))))))))))))
#print axioms pass7
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U16
