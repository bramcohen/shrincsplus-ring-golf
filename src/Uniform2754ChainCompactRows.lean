import Uniform2754ChainCompactRows0
import Uniform2754ChainCompactRows1
import Uniform2754ChainCompactRows2
import Uniform2754ChainCompactRows3
import Uniform2754ChainCompactRows4
import Uniform2754ChainCompactRows5
namespace Uniform2754.ChainCompact.Page.Rows
def blob : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0 => Rows0.blob
  | 1 => Rows1.blob
  | 2 => Rows2.blob
  | 3 => Rows3.blob
  | 4 => Rows4.blob
  | 5 => Rows5.blob
  | _ => fun _ _ _ => 0
def matrix (s k r m : ℕ) := End.matrix (k+m) (blob s k r m)
end Uniform2754.ChainCompact.Page.Rows
