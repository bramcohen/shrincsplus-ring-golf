import Uniform2754ChainPrefixProofSplitTicket
import Uniform2754ChainPrefixProofTrace3U32
import Uniform2754ChainPrefixProofDeckB4N3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U32
set_option maxHeartbeats 150000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 500000
set_option Elab.async false
noncomputable section
private def computed3 := pad (advance 32 3 3 Block4N3.table cuts (raisePage (loadStep main 4))) 12
private theorem slice3x0 : accept (computed3) ((main 3).1.take 16) ((main 3).2.take 16) = true := by decide +kernel
private theorem slice3x16 : accept (computed3) (((main 3).1.drop 16).take 16) (((main 3).2.drop 16).take 16) = true := by decide +kernel
private theorem slice3x32 : accept (computed3) ((((main 3).1.drop 16).drop 16).take 16) ((((main 3).2.drop 16).drop 16).take 16) = true := by decide +kernel
private theorem slice3x48 : accept (computed3) (((((main 3).1.drop 16).drop 16).drop 16).take 16) (((((main 3).2.drop 16).drop 16).drop 16).take 16) = true := by decide +kernel
private theorem slice3x64 : accept (computed3) ((((((main 3).1.drop 16).drop 16).drop 16).drop 16).take 16) ((((((main 3).2.drop 16).drop 16).drop 16).drop 16).take 16) = true := by decide +kernel
private theorem slice3x80 : accept (computed3) (((((((main 3).1.drop 16).drop 16).drop 16).drop 16).drop 16).take 16) (((((((main 3).2.drop 16).drop 16).drop 16).drop 16).drop 16).take 16) = true := by decide +kernel
private theorem slice3x96 : accept (computed3) (((((((main 3).1.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (((((((main 3).2.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) = true := by decide +kernel
theorem pass3 : ticket 32 3 (fun _ => Block4N3.table) cuts main (loadStep main 4) 12 3 = true := by
  change accept computed3 (main 3).1 (main 3).2 = true
  exact (joinAt 16 slice3x0 (joinAt 16 slice3x16 (joinAt 16 slice3x32 (joinAt 16 slice3x48 (joinAt 16 slice3x64 (joinAt 16 slice3x80 slice3x96))))))
#print axioms pass3
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U32
