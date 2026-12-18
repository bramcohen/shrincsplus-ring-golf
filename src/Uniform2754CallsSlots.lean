import Uniform2754CallsTrace
import Mathlib.Data.List.Nodup

/-! Allocation of real compression slots. Calls are grouped by site after
execution. The same slot cannot be generated in the two child subtrees. -/
namespace Uniform2754.Calls

/-- Entry e contributes steps 0 through t-1 in order. For a private site
these are the pair at degree 7 followed by the seven unary hashes. -/
def pack (d i t count : ℕ) : List Slot :=
  (List.range (count*t)).map fun q => ⟨d,i,q/t,q%t⟩

theorem pack_len (d i t count : ℕ) : (pack d i t count).length = count*t := by
  simp [pack]

theorem pack_once (d i t count : ℕ) : (pack d i t count).Nodup := by
  apply List.nodup_range.map
  intro a b h
  have hd : a/t = b/t := congrArg Slot.entry h
  have hm : a%t = b%t := congrArg Slot.step h
  calc
    a = a%t + t*(a/t) := (Nat.mod_add_div a t).symm
    _ = b%t + t*(b/t) := by rw [hd,hm]
    _ = b := Nat.mod_add_div b t

theorem pack_fields {x : Slot} {d i t count : ℕ} (hx : x ∈ pack d i t count) :
    x.depth = d ∧ x.site = i ∧ x.entry < count ∧ x.step < t := by
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp hx
  have b := List.mem_range.mp h
  have p : 0 < t := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le q) b)
  exact ⟨rfl,rfl,(Nat.div_lt_iff_lt_mul p).mpr b,Nat.mod_lt _ p⟩

def ancestor (d : ℕ) (x : Slot) := x.site / 2^(x.depth+1-d)

/-- Slots below a node at tree level d. The children of the root have
tree level one, hence their charges have depth zero. -/
structure Below (ls : List Layer) (d i : ℕ) (xs : List Slot) : Prop where
  valid : ∀ x ∈ xs, Allowed ls x
  once : xs.Nodup
  inside : ∀ x ∈ xs, d ≤ x.depth ∧ ancestor d x = i

variable {ls : List Layer} {d i t m n : ℕ} {xs ys : List Slot}

theorem Below.nil : Below ls d i [] :=
  ⟨by simp,by simp,by simp⟩

private theorem group (h : Below ls (d+1) i xs)
    (row : ⟨d,2^(d+1),m,t⟩ ∈ ls) (hi : i < 2^(d+1)) (hn : n ≤ m) :
    let block := pack d i t n ++ xs
    (∀ x ∈ block, Allowed ls x) ∧ block.Nodup ∧
      ∀ x ∈ block, d ≤ x.depth ∧ ancestor (d+1) x = i := by
  dsimp only
  refine ⟨?_, List.nodup_append.mpr ⟨pack_once ..,h.once,?_⟩,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨a,b,c,e⟩ := pack_fields hx
      exact ⟨_,row,a,b ▸ hi,Nat.lt_of_lt_of_le c hn,e⟩
    · exact h.valid x hx
  · intro x hx y hy eq
    subst y
    have := (h.inside x hy).1
    have := (pack_fields hx).1
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨a,b,_⟩ := pack_fields hx
      exact ⟨by omega,by simp [ancestor,a,b]⟩
    · exact ⟨Nat.le_of_succ_le (h.inside x hx).1,(h.inside x hx).2⟩

private theorem up (x : Slot) (hd : d ≤ x.depth) :
    ancestor d x = ancestor (d+1) x / 2 := by
  unfold ancestor
  rw [Nat.div_div_eq_div_mul,←Nat.pow_succ,show (x.depth + 1 - (d+1)).succ = x.depth + 1 - d by omega]

theorem Below.fork (left : Below ls (d+1) (2*i) xs)
    (right : Below ls (d+1) (2*i+1) ys) (row : ⟨d,2^(d+1),m,t⟩ ∈ ls)
    (hi : i < 2^d) (hn : n ≤ m+m) :
    Below ls d i ((pack d (2*i) t ((n+1)/2) ++ xs) ++ (pack d (2*i+1) t (n/2) ++ ys)) := by
  have z : 2^(d+1) = 2^d * 2 := Nat.pow_succ _ _
  obtain ⟨lv,ln,li⟩ := group left (n:=(n+1)/2) row (by omega) (by omega)
  obtain ⟨rv,rn,ri⟩ := group right (n:=n/2) row (by omega) (by omega)
  constructor
  · intro x hx
    exact (List.mem_append.mp hx).elim (lv x) (rv x)
  · refine List.nodup_append.mpr ⟨ln,rn,?_⟩
    intro x hx y hy eq
    subst y
    have := (li x hx).2
    have := (ri x hy).2
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨a,b⟩ := li x hx
      exact ⟨a,by rw [up x a,b]; omega⟩
    · obtain ⟨a,b⟩ := ri x hx
      exact ⟨a,by rw [up x a,b]; omega⟩

#print axioms Below.fork
end Uniform2754.Calls
