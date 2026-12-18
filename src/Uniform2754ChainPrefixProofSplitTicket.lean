import Uniform2754ChainPrefixProofSparseRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
open Finset Contacts Paths _root_.Alias29.Radix
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000


theorem combineChunks {P : PartialPage} {F F' : Fine} {G G' : Pool}
    (a : accept P F G = true) (b : accept P F' G' = true) :
    accept P (F++F') (G++G') = true := by
  simp only [accept,List.all_append,Bool.and_eq_true] at *
  exact ⟨⟨a.1,b.1⟩,a.2,b.2⟩

theorem joinAt (m : ℕ) {P : PartialPage} {F : Fine} {G : Pool}
    (a : accept P (F.take m) (G.take m) = true)
    (b : accept P (F.drop m) (G.drop m) = true) :
    accept P F G = true := by
  simpa only [List.take_append_drop] using combineChunks a b
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
