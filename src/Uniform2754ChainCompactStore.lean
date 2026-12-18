import Uniform2754ChainCompactStoreRoot
import Uniform2754ChainCompactStore1
import Uniform2754ChainCompactStore2
import Uniform2754ChainCompactStore3
import Uniform2754ChainCompactStore4
import Uniform2754ChainCompactStore5
import Uniform2754ChainCompactStore6
import Uniform2754ChainCompactStore7
import Uniform2754ChainCompactStore8
import Uniform2754ChainCompactStore9
import Uniform2754ChainCompactStore10
namespace Uniform2754.ChainCompact.Page.Dataset
def tags (q u : ℕ) : ℕ → ℕ → ℕ
  | 0 => B0.read q u
  | 1 => B1.read q u
  | 2 => B2.read q u
  | 3 => B3.read q u
  | 4 => B4.read q u
  | 5 => B5.read q u
  | 6 => B6.read q u
  | 7 => B7.read q u
  | 8 => B8.read q u
  | 9 => B9.read q u
  | 10 => B10.read q u
  | _ => fun _ => 0
def shape : ℕ → ℕ → ℕ → ℕ
  | 0 => B0.lookup
  | 1 => B1.lookup
  | 2 => B2.lookup
  | 3 => B3.lookup
  | 4 => B4.lookup
  | 5 => B5.lookup
  | 6 => B6.lookup
  | 7 => B7.lookup
  | 8 => B8.lookup
  | 9 => B9.lookup
  | 10 => B10.lookup
  | _ => fun _ _ => 0
def store (q u : ℕ) : Store := ⟨tags q u,shape⟩
theorem root_tags (q u : ℕ) : (store q u).tags 0 = (root q u).tags 0 := rfl
theorem root_shape (q u : ℕ) : (store q u).shape 0 = (root q u).shape 0 := rfl
theorem root_eq (q u : ℕ) (s : Mix.State) (i : ℕ) :
    Page.price (store q u) q 0 s i = Page.price (root q u) q 0 s i := by
  simp only [Page.price,lane,Page.shape,tag,code,root_tags,root_shape]
end Uniform2754.ChainCompact.Page.Dataset
