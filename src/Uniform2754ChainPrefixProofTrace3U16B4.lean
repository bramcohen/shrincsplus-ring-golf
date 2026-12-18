import Uniform2754ChainPrefixProofSplitTicket
import Uniform2754ChainPrefixProofTrace3U16
import Uniform2754ChainPrefixProofDeckB4N3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U16
set_option maxHeartbeats 150000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 500000
set_option Elab.async false
noncomputable section
private def computed4 := pad (advance 16 4 3 Block4N3.table cuts (raisePage (loadStep main 5))) 12
private theorem slice4x0 : accept (computed4) ((main 4).1.take 14) ((main 4).2.take 14) = true := by decide +kernel
private theorem slice4x14 : accept (computed4) (((main 4).1.drop 14).take 14) (((main 4).2.drop 14).take 14) = true := by decide +kernel
private theorem slice4x28 : accept (computed4) ((((main 4).1.drop 14).drop 14).take 14) ((((main 4).2.drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice4x42 : accept (computed4) (((((main 4).1.drop 14).drop 14).drop 14).take 14) (((((main 4).2.drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice4x56 : accept (computed4) ((((((main 4).1.drop 14).drop 14).drop 14).drop 14).take 14) ((((((main 4).2.drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice4x70 : accept (computed4) (((((((main 4).1.drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((main 4).2.drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice4x84 : accept (computed4) ((((((((main 4).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((main 4).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice4x98 : accept (computed4) (((((((((main 4).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((main 4).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice4x112 : accept (computed4) ((((((((((main 4).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((((main 4).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice4x126 : accept (computed4) (((((((((((main 4).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((((main 4).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice4x140 : accept (computed4) (((((((((((main 4).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14) (((((((((((main 4).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14) = true := by decide +kernel
theorem pass4 : ticket 16 3 (fun _ => Block4N3.table) cuts main (loadStep main 5) 12 4 = true := by
  change accept computed4 (main 4).1 (main 4).2 = true
  exact (joinAt 14 slice4x0 (joinAt 14 slice4x14 (joinAt 14 slice4x28 (joinAt 14 slice4x42 (joinAt 14 slice4x56 (joinAt 14 slice4x70 (joinAt 14 slice4x84 (joinAt 14 slice4x98 (joinAt 14 slice4x112 (joinAt 14 slice4x126 slice4x140))))))))))
#print axioms pass4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U16
