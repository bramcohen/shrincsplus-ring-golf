import Uniform2754HighSourceOrbitAxes
import Uniform2754HighSourceOrbitFlat
import Uniform2754HighSourceOrbitMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 21000

def pivot35 (k : ℕ) := (7*(35-k)+5)/10
def premium35 (k : ℕ) :=
  let d := (35-k).choose (pivot35 k)
  (2^128+d-1)/d
def row35 (k : ℕ) :=
  let r := lookup sparseTuned k
  r ++ List.replicate (pivot35 k-r.length) 0 ++ [premium35 k]
def seed35 := seed fun k h => if k<6 then perRole (row35 k) h else if h=0 then 1 else 0

def target35 (k h : ℕ) := if k+h<35 then get (lookup sparseReceipt k) h else 2^128
def check35 := (List.range 6).all fun k =>
  agrees ((List.range (79-k)).map (target35 k)) (curve (79-k) (row35 k))

theorem checked35 : check35=true := by decide +kernel

theorem pick35 {x : List ℕ} (f : ℕ → ℕ) {i : ℕ} (h : i<x.length) :
    get (x.map f) i=f (x[i]) := by
  induction x generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using h)

theorem charge35 (k h : ℕ) (c : k<6) (b : k+h≤78) :
    (if k+h<35 then limit sparseReceipt k h else 1) ≤
    charge radius (fun j => j.factorial * seed35 (terminal k j)) h := by
  have v := List.all_eq_true.mp checked35 k (List.mem_range.mpr c)
  have p := paid v h
  have t : h<79-k := by omega
  rw [pick35 _ (by simpa using t),List.getElem_range] at p
  have x : (if k+h<35 then limit sparseReceipt k h else 1)=(target35 k h:ℚ)/2^128 := by
    unfold target35 limit
    split <;> norm_num
  simp only [seed35,atSeed,if_pos c]
  rw [x,show (fun j => j.factorial * perRole (row35 k) j)=lift (row35 k) by
    funext j
    have q : (j.factorial:ℚ)≠0 := by positivity
    unfold perRole
    field_simp,←curveEq _ t]
  exact div_le_div_of_nonneg_right (by exact_mod_cast p) (by positivity)

theorem high35 (k : ℕ) (c : 6≤k) (A : Rates) :
    ordered seed35 k A = ordered (cappedSeed 6) k A := by
  simp only [ordered,seed35,cappedSeed,atSeed,if_neg (not_lt.mpr c)]

#print axioms charge35
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
