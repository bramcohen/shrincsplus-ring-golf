import Uniform2753TopTransfer
import Alias29ColumnFamilySites
import Alias29ColumnPhysical
namespace Uniform2753.Top
open ShrincsGolf ShrincsGolfCandidate.Match Shp Alias29.Shortage
open Short2755.Primary.RootGame.Alias29.External.Experiment
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] siteBook

theorem fits : Keys.Family.Fits false root 10 0 = true := by decide +kernel

theorem climb (d i : ℕ) : Keys.Family.up d i = i / 2^d := by
  induction d with
  | zero => simp [Keys.Family.up]
  | succ d ih => rw [Keys.Family.up,ih,Nat.div_div_eq_div_mul,pow_succ]

-- The existing book has eight level codes. Index values above 2047 are
-- unused in this tree, so its ninth level fits in the same book.
def encode (x : Keys.Family.Site) : Site :=
  ⟨if x.k = 9 then 1 else x.k,if x.k = 9 then 2048+x.i else x.i,x.n,x.a,x.b⟩

def logical (v : Leaves) : TopSites → Keys.Family.Site := Keys.Family.below v root 10 0

theorem range (v : Leaves) (j : TopSites) :
    let x := logical v j
    1 ≤ x.k ∧ x.k ≤ 9 ∧ x.i < 512 ∧ x.n < 12 := by
  have h := (Keys.Family.below_ok false v root 10 0 (by decide) fits).2 j
  let x := logical v j
  change Keys.Family.Within false 10 0 x ∧ x.k < 10 at h
  have e := h.1.2.2
  rw [climb] at e
  have low := h.1.1.1
  have lt : x.i < 1 * 2^(10-x.k) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by rw [e];decide)
  have m : 2^(10-x.k) ≤ (2^9:ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨low,Nat.le_of_lt_succ h.2,by change x.i < 512;omega,h.1.1.2.2.2.1⟩

theorem encode_ok (v : Leaves) (j : TopSites) : (encode (logical v j)).ok := by
  have h := range v j
  simp only [Site.ok,encode]
  split_ifs <;> omega

theorem unique (v : Leaves) : Function.Injective (fun j => encode (logical v j)) := by
  intro i j h
  change encode (logical v i) = encode (logical v j) at h
  apply (Keys.Family.below_ok false v root 10 0 (by decide) fits).1
  change logical v i = logical v j
  have hi := range v i
  have hj := range v j
  generalize logical v i = a at *
  generalize logical v j = b at *
  cases a;cases b
  simp only [encode,Site.mk.injEq,Keys.Family.Site.mk.injEq] at *
  split_ifs at h <;> grind

variable {D : Finset Query}
def locations (inc : siteBook ⊆ D) (v : Leaves) : TopSites ↪ D where
  toFun j := ⟨(encode (logical v j)).query,inc (Site.inside (encode_ok v j))⟩
  inj' i j e := unique v (Site.inj (encode_ok v i) (encode_ok v j) (congrArg Subtype.val e))

def install (inc : siteBook ⊆ D) (v : Lower D) : Placement D TopSites where
  pick t := locations inc (v.leaves t)
  fixed x y h := by
    refine congrArg (locations inc) (v.stable x y ?_)
    intro d hd
    apply h
    intro j e
    apply hd
    rw [← e]
    exact Site.inside (encode_ok _ j)

theorem bill (inc : siteBook ⊆ D) (v : Lower D) :
    ShrincsGolfCandidate.CodeW.umean (D → Ans) (price (install inc v)) ≤ (1:ℚ)/2^132 :=
  transfer _
#print axioms bill
end
end Uniform2753.Top
