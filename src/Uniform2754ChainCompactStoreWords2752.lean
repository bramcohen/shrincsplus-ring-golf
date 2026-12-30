import Uniform2754ChainCompactStoreRoot
import Uniform2754ChainCompactStore1Words2752
import Uniform2754ChainCompactStore2Words2752
import Uniform2754ChainCompactStore3Words2752
import Uniform2754ChainCompactStore4Words2752
import Uniform2754ChainCompactStore5Words2752
import Uniform2754ChainCompactStore6Words2752
import Uniform2754ChainCompactStore7Words2752
import Uniform2754ChainCompactStore8Words2752
import Uniform2754ChainCompactStore9Words2752
import Uniform2754ChainCompactStore10Words2752
namespace Uniform2754.ChainCompact.Page.Dataset
def tags (q u : ℕ) : ℕ → ℕ → ℕ
  | 0 => B0.read q u
  | 1 => WordsB1.read q u
  | 2 => WordsB2.read q u
  | 3 => WordsB3.read q u
  | 4 => WordsB4.read q u
  | 5 => WordsB5.read q u
  | 6 => WordsB6.read q u
  | 7 => WordsB7.read q u
  | 8 => WordsB8.read q u
  | 9 => WordsB9.read q u
  | 10 => WordsB10.read q u
  | _ => fun _ => 0
def shape : ℕ → ℕ → ℕ → ℕ
  | 0 => B0.lookup
  | 1 => WordsB1.lookup
  | 2 => WordsB2.lookup
  | 3 => WordsB3.lookup
  | 4 => WordsB4.lookup
  | 5 => WordsB5.lookup
  | 6 => WordsB6.lookup
  | 7 => WordsB7.lookup
  | 8 => WordsB8.lookup
  | 9 => WordsB9.lookup
  | 10 => WordsB10.lookup
  | _ => fun _ _ => 0
def store (q u : ℕ) : Store := ⟨tags q u,shape⟩
theorem root_tags (q u : ℕ) : (store q u).tags 0 = (root q u).tags 0 := rfl
theorem root_shape (q u : ℕ) : (store q u).shape 0 = (root q u).shape 0 := rfl
theorem root_eq (q u : ℕ) (s : Mix.State) (i : ℕ) :
    Page.price (store q u) q 0 s i = Page.price (root q u) q 0 s i := by
  simp only [Page.price,lane,Page.shape,tag,code,root_tags,root_shape]
#print axioms root_tags
#print axioms root_shape
#print axioms root_eq
end Uniform2754.ChainCompact.Page.Dataset
