import Uniform2754SmallRowShape
import Uniform2754SmallWitness
namespace Uniform2754.Small.Digits.Upper
open Short2755.Primary.RootGame.Alias29 Reentry Reentry.ChainBins.Spill ChainCompact.Page.Rows Packed.Dense
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

def vec (m : ℕ) (f : ℕ → ℤ) := (List.range (9-m)).map f
def stack (m : ℕ) (rows : List (List ℤ)) :=
  vec m (fun i => (rows.map fun row => row.getD i 0).sum)
def L (j : ℕ) := Paths.cap (rowBlock j)+2
def page (j m x y : ℕ) :=
  vec m fun k => isum (fun z => isum (sparseFused (rowWidth j) (rowBlock j) k m 0 0 x y z) (L j)) (L j)
def band (j m x : ℕ) := stack m ((List.range (L j)).map (page j m x))
def whole (j m : ℕ) := stack m ((List.range (L j)).map (band j m))
def goal (j m : ℕ) := vec m fun k => (target (k+m) (blob j k 0 m) : ℤ)

theorem getVec (m : ℕ) (f : ℕ → ℤ) (i : ℕ) (hi : i < 9-m) :
    (vec m f).getD i 0 = f i := by
  simp [vec,List.getD,hi,List.getElem?_eq_getElem]

theorem getStack (m : ℕ) (f : ℕ → List ℤ) (d i : ℕ) (hi : i < 9-m) :
    (stack m ((List.range d).map f)).getD i 0 = isum (fun a => (f a).getD i 0) d := by
  rw [stack,getVec _ _ _ hi,List.map_map]
  induction d with
  | zero => simp [isum]
  | succ d ih => rw [isum,←ih,List.range_succ];simp

theorem certify (j m : ℕ) (ok : whole j m = goal j m) (k : ℕ) (hk : k+m ≤ 8) :
    confirms (rowWidth j) (rowBlock j) k m 0 0 (blob j k 0 m) = true := by
  have hi : k < 9-m := by omega
  have e := congrArg (fun a : List ℤ => a.getD k 0) ok
  simp only [whole,band,page,goal,getStack m _ _ k hi,getVec m _ k hi] at e
  unfold confirms
  rw [sparseFusedEq _ _ _ _ _ _ (Or.inl rfl),Nat.add_zero]
  exact decide_eq_true e

theorem assemble {j : ℕ} (hj : j < 4)
    (ok : ∀ m ≤ 4, (j=0 → m=0) → whole j m = goal j m) : RowShape j := by
  intro k _ m hm hk hz
  exact ⟨certify _ _ (ok m hm hz) k hk,fun _ impossible => by omega⟩

end Uniform2754.Small.Digits.Upper
