import Uniform2754ChainPrefixProofSplitTicket
import Uniform2754ChainPrefixProofTrace3U16
import Uniform2754ChainPrefixProofDeckB4N3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U16
set_option maxHeartbeats 150000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 500000
set_option Elab.async false
noncomputable section
private def computed5 := pad (advance 16 5 3 Block4N3.table cuts (raisePage (loadStep main 6))) 12
private theorem slice5x0 : accept (computed5) ((main 5).1.take 14) ((main 5).2.take 14) = true := by decide +kernel
private theorem slice5x14 : accept (computed5) (((main 5).1.drop 14).take 14) (((main 5).2.drop 14).take 14) = true := by decide +kernel
private theorem slice5x28 : accept (computed5) ((((main 5).1.drop 14).drop 14).take 14) ((((main 5).2.drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice5x42 : accept (computed5) (((((main 5).1.drop 14).drop 14).drop 14).take 14) (((((main 5).2.drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice5x56 : accept (computed5) ((((((main 5).1.drop 14).drop 14).drop 14).drop 14).take 14) ((((((main 5).2.drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice5x70 : accept (computed5) (((((((main 5).1.drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((main 5).2.drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice5x84 : accept (computed5) ((((((((main 5).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((main 5).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice5x98 : accept (computed5) (((((((((main 5).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((main 5).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice5x112 : accept (computed5) ((((((((((main 5).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((((main 5).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice5x126 : accept (computed5) (((((((((((main 5).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((((main 5).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice5x140 : accept (computed5) (((((((((((main 5).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14) (((((((((((main 5).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14) = true := by decide +kernel
theorem pass5 : ticket 16 3 (fun _ => Block4N3.table) cuts main (loadStep main 6) 12 5 = true := by
  change accept computed5 (main 5).1 (main 5).2 = true
  exact (joinAt 14 slice5x0 (joinAt 14 slice5x14 (joinAt 14 slice5x28 (joinAt 14 slice5x42 (joinAt 14 slice5x56 (joinAt 14 slice5x70 (joinAt 14 slice5x84 (joinAt 14 slice5x98 (joinAt 14 slice5x112 (joinAt 14 slice5x126 slice5x140))))))))))
#print axioms pass5
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U16
