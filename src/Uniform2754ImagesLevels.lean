import Uniform2754ImagesSameRoot
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option exponentiation.threshold 600
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
section
variable (w : Width) (p : Place) (x : Bases)

def readUpper (t : Table) (c : Channel) (y : Pair) :=
  t ⟨upper p c y.1.toFin y.2.toFin,upper_bound ..⟩
def combine (b n : ℕ) (l r : List Node) :=
  (disc (eqr (rsd b)) l r (l.length + r.length)).take n

def directList (t : Table) : RowsSpec → ℕ → List Node
  | [], j => let o := Fin.ofNat 64 j
             labels (actualRoot t w (widen p) o (x o))
  | (b,n)::xs,j =>
    let a := directList t xs (2*j)
    let c := directList t xs (2*j+1)
    let k := Channel.merge (Fin.ofNat 5 xs.length) (Fin.ofNat 32 j)
    (combine b n a c).map fun y => merkleNodeOf (readUpper p t k y)

def directOffers (t : Table) :=
  combine 7 722181 (directList w p x t (levels w) 0) (directList w p x t (levels w) 1)

variable (h : Draw)
theorem privateList (o : Fin 64) (b : o.val < w.owners) (e : ¬exception w p x h) :
    vls merkleNodeOf rsd (privateShape w) ((leaf p w o (x o).1 (x o).2).get h) =
      labels (actualRoot (packets h) w (widen p) o (x o)) := by
  have a := allGood w p x h o b e
  unfold atLeaf at a
  rw [leaf_eq] at a ⊢
  rw [owner_values w _ _ a]
  exact congrArg labels (funext fun k => (matchesEntry w o k p x h e b).symm)

theorem mergeRead (j k : ℕ) (hj : j < 32) (hk : k < 5) :
    readUpper p (packets h) (.merge (Fin.ofNat 5 k) (Fin.ofNat 32 j)) =
      (channel p (.merge ⟨k,hk⟩ ⟨j,hj⟩)).get h := by
  have a : Fin.ofNat 5 k = ⟨k,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  have b : Fin.ofNat 32 j = ⟨j,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
  rw [a,b]
  rfl
#print axioms privateList
#print axioms mergeRead
end

variable (w : Width) (p : Place) (x : Bases)
variable (h : Draw)
theorem joined {s : Shp} (b n : ℕ) (l r : Indexed s) (f : Answers) :
    vls merkleNodeOf rsd (.join b n s s) ((l,r),f) =
      (combine b n (vls merkleNodeOf rsd s l) (vls merkleNodeOf rsd s r)).map
        (fun y => merkleNodeOf (f y)) := by rw [vls,lst];rfl

theorem listsEqual (e : ¬exception w p x h) (xs : RowsSpec) (j : ℕ)
    (ht : xs.length ≤ 5) (hj : (j+1)*2^xs.length ≤ 64)
    (bnd : (j+1)*2^xs.length ≤ w.owners) :
    vls merkleNodeOf rsd (tree w xs) ((climb w p x xs j ht hj).get h) =
    directList w p x (packets h) xs j := by
  induction xs generalizing j with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one] at hj bnd
    have eq : Fin.ofNat 64 j = ⟨j,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    rw [directList,eq,climb]
    exact privateList w p x h ⟨j,hj⟩ bnd e
  | cons bn xs ih =>
    obtain ⟨b,n⟩ := bn
    simp only [List.length_cons,Nat.pow_succ,←Nat.mul_assoc] at hj bnd
    have eq : (2*j+1+1)*2^xs.length = (j+1)*2^xs.length*2 := by ring
    have k : (2*j+1)*2^xs.length ≤ (2*j+1+1)*2^xs.length :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have jj : j < 32 := by have := Nat.le_mul_of_pos_right (j+1) (Nat.two_pow_pos xs.length);omega
    have hl : xs.length < 5 := by simp at ht;omega
    simp only [tree,climb,Reader.expand,branch_eq]
    erw [joined (s:=tree w xs) b n]
    rw [directList,mergeRead p h j xs.length jj hl,ih (2*j) _ _ (by omega),ih (2*j+1) _ _ (by omega)]
#print axioms listsEqual
end
end Uniform2754.Calls.Wire.Opening
