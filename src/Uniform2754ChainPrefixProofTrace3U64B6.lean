import Uniform2754ChainPrefixProofSplitTicket
import Uniform2754ChainPrefixProofTrace3U64
import Uniform2754ChainPrefixProofDeckB4N3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U64
set_option maxHeartbeats 150000000
set_option maxRecDepth 38000
set_option exponentiation.threshold 500000
set_option Elab.async false
noncomputable section
private def computed6 := pad (advance 64 6 3 Block4N3.table cuts (raisePage (loadStep main 7))) 12
private theorem slice6x0 : accept (computed6) ((main 6).1.take 14) ((main 6).2.take 14) = true := by decide +kernel
private theorem slice6x14 : accept (computed6) (((main 6).1.drop 14).take 14) (((main 6).2.drop 14).take 14) = true := by decide +kernel
private theorem slice6x28 : accept (computed6) ((((main 6).1.drop 14).drop 14).take 14) ((((main 6).2.drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice6x42 : accept (computed6) (((((main 6).1.drop 14).drop 14).drop 14).take 14) (((((main 6).2.drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice6x56 : accept (computed6) ((((((main 6).1.drop 14).drop 14).drop 14).drop 14).take 14) ((((((main 6).2.drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice6x70 : accept (computed6) (((((((main 6).1.drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((main 6).2.drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice6x84 : accept (computed6) ((((((((main 6).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((main 6).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice6x98 : accept (computed6) (((((((((main 6).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((main 6).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice6x112 : accept (computed6) ((((((((((main 6).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) ((((((((((main 6).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice6x126 : accept (computed6) (((((((((((main 6).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) (((((((((((main 6).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).take 14) = true := by decide +kernel
private theorem slice6x140 : accept (computed6) (((((((((((main 6).1.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14) (((((((((((main 6).2.drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14).drop 14) = true := by decide +kernel
theorem pass6 : ticket 64 3 (fun _ => Block4N3.table) cuts main (loadStep main 7) 12 6 = true := by
  change accept computed6 (main 6).1 (main 6).2 = true
  exact (joinAt 14 slice6x0 (joinAt 14 slice6x14 (joinAt 14 slice6x28 (joinAt 14 slice6x42 (joinAt 14 slice6x56 (joinAt 14 slice6x70 (joinAt 14 slice6x84 (joinAt 14 slice6x98 (joinAt 14 slice6x112 (joinAt 14 slice6x126 slice6x140))))))))))
#print axioms pass6
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U64
