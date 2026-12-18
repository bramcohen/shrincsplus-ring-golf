import Uniform2754SmallPanelPad
namespace Uniform2754.Small.Panel.EndFast
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 240000

abbrev Matrix := List (List (ℕ × ℕ))
def matrix (q k j : ℕ) : Matrix :=
  (List.range (j+1)).map (fun w =>
    (List.range (j-w+1)).map (data q k (q-k-j) w))

abbrev Bank := ∀ k j : ℕ, Matrix
def Correct (q : ℕ) (db : Bank) := ∀ k j, db k j = matrix q k j

def read (db : Bank) (q k n w h : ℕ) :=
  let j := q-k-n
  if k+n ≤ q ∧ w+h ≤ j then
    ((db k j)[w]?.getD [])[h]?.getD (0,0)
  else data q k n w h

theorem read_ok (db : Bank) (q : ℕ) (ok : Correct q db) (k n w h : ℕ) :
    read db q k n w h = data q k n w h := by
  unfold read
  dsimp only
  split
  · have a : w < q-k-n+1 := by omega
    have b : h < q-k-n-w+1 := by omega
    rw [ok,matrix,List.getElem?_map,List.getElem?_range a]
    simp only [Option.map_some,Option.getD_some,List.getElem?_map,List.getElem?_range b]
    rw [show q-k-(q-k-n)=n by omega]
  · rfl

def dict (q : ℕ) (db : Bank) (ok : Correct q db) : Dictionary :=
  fun q' k n w h =>
    if hq : q'=q then ⟨read db q k n w h,by subst q';exact read_ok db q ok k n w h⟩
    else ⟨_,rfl⟩
#print axioms read_ok
end Uniform2754.Small.Panel.EndFast
