import Uniform2754ChainPrefixProofSparseFinish
import Uniform2754ChainPrefixProofDeckB0N3Ready
import Uniform2754ChainPrefixProofDeckB1N3Ready
import Uniform2754ChainPrefixProofDeckB4N3
import Uniform2754ChainPrefixProofDeckB5N3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U16
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false

def useDeck (a : ℕ) :=
  if a=0 then Block0N3.table else if a=1 then Block1N3.table
  else if a<8 then Block4N3.table else Block5N3.table

theorem useDeckOK
    (h4 : Agrees Block4N3.table 3 16 2)
    (h5 : Agrees Block5N3.table 3 16 8) (j : ℕ) (hj : j < 11) :
    Agrees (useDeck j) 3 16 j := by
  apply reindexMaster hj
  by_cases h0 : j=0
  · subst j;exact Block0N3.checked
  by_cases h1 : j=1
  · subst j;exact Block1N3.checked
  have e : ¬ j<2 := by omega
  by_cases h8 : j<8
  · simpa only [repWidth,repBlock,useDeck,h0,h1,e,h8,if_true,if_false] using h4
  simpa only [repWidth,repBlock,useDeck,h0,h1,e,h8,if_true,if_false] using h5

#print axioms useDeckOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace3U16
