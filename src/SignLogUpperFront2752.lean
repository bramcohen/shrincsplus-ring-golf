import SignLogCapDescendant2752

/-! See SignLogUpperFront2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
set_option autoImplicit false
variable {V W : Type}

structure Line (V : Type) where
  test : V → V → Bool
  left : List V
  right : List V

def Line.limit (q : Line V) := stopStep q.left q.right
def Line.past (q : Line V) := disc q.test q.left q.right
def Line.row (q : Line V) := newp q.test q.left q.right
def Line.allPairs (q : Line V) := q.past q.limit

def Front (q : Line V) (n t : ℕ) (rest : List (V × V)) : Prop :=
  t ≤ q.limit ∧ ∃ used, used.length = n ∧ q.past t = used ++ rest

variable {q : Line V} {n t cap : ℕ} {e : V × V} {rest : List (V × V)}

theorem Front.zero (q : Line V) : Front q 0 0 [] := ⟨Nat.zero_le _,[],rfl,rfl⟩

theorem Front.next (a : Front q n t []) (need : n < q.allPairs.length) : t < q.limit := by
  obtain ⟨le,used,len,eq⟩ := a
  apply Nat.lt_of_le_of_ne le
  intro done
  rw [done,List.append_nil] at eq
  rw [Line.allPairs,eq,len] at need
  omega

theorem Front.draw (a : Front q n t []) (need : n < q.allPairs.length) :
    t / 2 < (if t % 2 = 0 then q.left else q.right).length ∧
    t / 2 + t % 2 ≤ (if t % 2 = 0 then q.right else q.left).length := by
  have h := a.next need
  unfold Line.limit stopStep at h
  split <;> omega

theorem Front.charge (a : Front q n t []) (need : n < q.allPairs.length) :
    Front q n (t+1) (q.row t) := by
  refine ⟨a.next need,?_⟩
  obtain ⟨_,used,len,eq⟩ := a
  rw [List.append_nil] at eq
  exact ⟨used,len,by rw [← eq]; rfl⟩

theorem Front.hit (a : Front q n t (e::rest)) :
    Front q (n+1) t rest ∧ q.allPairs[n]? = some e := by
  obtain ⟨le,used,len,eq⟩ := a
  refine ⟨⟨le,used ++ [e],by simp [len],by simp [eq]⟩,?_⟩
  have pre : q.past t <+: q.allPairs := disc_prefix q.test q.left q.right le
  obtain ⟨tail,full⟩ := pre
  rw [← full,eq,List.append_assoc,← len,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem Front.record (a : Front q n t (e::rest)) (room : n < cap) (f : V × V → W) :
    ((q.allPairs.take cap).map f)[n]? = some (f e) := by
  rw [List.getElem?_map,List.getElem?_take_of_lt room,a.hit.2]
  rfl

def Demand (q : Line V) (f : V × V → W) (n : ℕ) (xs : List W) : Prop :=
  xs <+: (q.allPairs.drop n).map f

variable {f : V × V → W} {x : W} {xs : List W}

theorem Demand.need (d : Demand q f n (x::xs)) : n < q.allPairs.length := by
  have len := List.IsPrefix.length_le d
  rw [List.length_cons,List.length_map,List.length_drop] at len
  omega

theorem Demand.emit (d : Demand q f n (x::xs)) (a : Front q n t (e::rest)) :
    x = f e ∧ Demand q f (n+1) xs := by
  have head := a.hit.2
  have h : (q.allPairs.drop n)[0]? = some e := by rw [List.getElem?_drop,Nat.add_zero,head]
  obtain ⟨ys,eq⟩ : ∃ ys, q.allPairs.drop n = e::ys := by
    cases u : q.allPairs.drop n with
    | nil => rw [u] at h; cases h
    | cons y ys =>
      rw [u] at h
      exact ⟨ys,by cases h; rfl⟩
  obtain ⟨tail,pre⟩ := d
  rw [eq,List.map_cons,List.cons_append,List.cons.injEq] at pre
  exact ⟨pre.1,tail,by rw [← List.drop_drop,eq]; exact pre.2⟩

#print axioms Front.zero
#print axioms Front.next
#print axioms Front.draw
#print axioms Front.charge
#print axioms Front.hit
#print axioms Front.record
#print axioms Demand.need
#print axioms Demand.emit
end Alias29.U2752.LogHeap.Logical.Upper
