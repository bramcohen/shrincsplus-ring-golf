import Uniform2754ChainCompactFullPrepared0
import Uniform2754ChainCompactFullPrepared1
import Uniform2754ChainCompactFullPrepared2
import Uniform2754ChainCompactFullPrepared3
import Uniform2754ChainCompactFullPrepared4
import Uniform2754ChainCompactFullPrepared5
namespace Uniform2754.ChainCompact.Full.Prepared
def book (j k r m : ℕ) : {w : List Item // w = make Page.Rows.blob j k r m} :=
  match j with
  | 0 => S0.row k r m
  | 1 => S1.row k r m
  | 2 => S2.row k r m
  | 3 => S3.row k r m
  | 4 => S4.row k r m
  | 5 => S5.row k r m
  | _ => ⟨_,rfl⟩
def db : Directory := fun j k r m => (book j k r m).val
theorem good : Good Page.Rows.blob db := fun j k r m => (book j k r m).property
#print axioms good
end Uniform2754.ChainCompact.Full.Prepared
