import Uniform2754ChainLateProofSatCatalog

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Billing
open Sparse
noncomputable section
set_option maxHeartbeats 3200000

/-- A column scan checks every source record and sets the bit at its
indexed location. Complete coverage witnesses a source for each price. -/
def finePair (x : Bool × Window × ℕ) : RowKey × ℕ := (⟨x.1,0,x.2.1⟩,x.2.2)
def otherPair (x : Bool × ℕ × ℕ × ℕ) : RowKey × ℕ :=
  (⟨x.1,1,⟨x.2.1,x.2.2.1,0,0,0,0,0⟩⟩,x.2.2.2)
def pairs (F : Sparse.Fine) (G : Sparse.Pool) := F.map finePair ++ G.map otherPair

def seen (C : Catalog) (L : List (RowKey × ℕ)) : ℕ :=
  L.foldr (fun x z => (1 <<< C.locate x.1.code) ||| z) 0

theorem exists_entry {C : Catalog} {L : List (RowKey × ℕ)} {j : ℕ}
    (h : (seen C L).testBit j = true) : ∃ x ∈ L, C.locate x.1.code = j := by
  induction L with
  | nil => simp [seen] at h
  | cons x xs ih =>
    rw [show seen C (x::xs) = (1 <<< C.locate x.1.code) ||| seen C xs from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with head|tail
    · refine ⟨x,List.mem_cons_self ..,?_⟩
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at head
      simpa [eq_comm] using head
    obtain ⟨a,ha,eq⟩ := ih tail
    exact ⟨a,List.mem_cons_of_mem _ ha,eq⟩

theorem fine_hit (i : Bool) (w : Window) (F : Sparse.Fine)
    (h : ∃ x ∈ F, x.1 = i ∧ x.2.1 = w) :
    ∃ v, fineFind i w F = some v ∧ (i,w,v) ∈ F := by
  induction F with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨a,b,v⟩ := x
    rw [fineFind]
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨v,rfl,List.mem_cons_self ..⟩
    rename_i miss
    have hh : ∃ x ∈ xs, x.1 = i ∧ x.2.1 = w := by
      obtain ⟨z,hz,ha,hb⟩ := h
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (miss ⟨ha.symm,hb.symm⟩).elim
      exact ⟨z,hz,ha,hb⟩
    obtain ⟨z,hz,hv⟩ := ih hh
    exact ⟨z,hz,List.mem_cons_of_mem _ hv⟩

theorem pool_hit (i : Bool) (k r : ℕ) (G : Sparse.Pool)
    (h : ∃ x ∈ G, x.1 = i ∧ x.2.1 = k ∧ x.2.2.1 = r) :
    ∃ v, poolFind i k r G = some v ∧ (i,k,r,v) ∈ G := by
  induction G with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨a,b,c,v⟩ := x
    rw [poolFind]
    split
    · rename_i e
      obtain ⟨rfl,rfl,rfl⟩ := e
      exact ⟨v,rfl,List.mem_cons_self ..⟩
    rename_i miss
    have hh : ∃ x ∈ xs, x.1 = i ∧ x.2.1 = k ∧ x.2.2.1 = r := by
      obtain ⟨z,hz,ha,hb,hc⟩ := h
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (miss ⟨ha.symm,hb.symm,hc.symm⟩).elim
      exact ⟨z,hz,ha,hb,hc⟩
    obtain ⟨z,hz,hv⟩ := ih hh
    exact ⟨z,hz,List.mem_cons_of_mem _ hv⟩
theorem pair_hit {F : Sparse.Fine} {G : Sparse.Pool} {x : RowKey × ℕ}
    (hx : x ∈ pairs F G) :
    ∃ v, source (fromRows F G) x.1 = some v ∧ (x.1,v) ∈ pairs F G := by
  rcases List.mem_append.mp hx with hf|hg
  · obtain ⟨⟨i,w,z⟩,hm,rfl⟩ := List.mem_map.mp hf
    obtain ⟨v,eq,h⟩ := fine_hit i w F ⟨_,hm,rfl,rfl⟩
    exact ⟨v,eq,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,h,rfl⟩))⟩
  obtain ⟨⟨i,k,r,z⟩,hm,rfl⟩ := List.mem_map.mp hg
  obtain ⟨v,eq,h⟩ := pool_hit i k r G ⟨_,hm,rfl,rfl,rfl⟩
  exact ⟨v,eq,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,h,rfl⟩))⟩

def Catalog.column (C : Catalog) (F : Sparse.Fine) (G : Sparse.Pool) (values : ℕ) :=
  let L := pairs F G
  (L.all fun x =>
    let j := C.locate x.1.code
    decide (C.key j = x.1 ∧ _root_.Uniform2754.DirectKernel.slice C.bits j values = x.2)) &&
    (seen C L == (1 <<< C.size) - 1)

theorem Catalog.column_eq {C : Catalog} {F : Sparse.Fine} {G : Sparse.Pool} {values : ℕ}
    (h : C.column F G values = true) (j : ℕ) (hj : j < C.size) :
    source (fromRows F G) (C.key j) = some (_root_.Uniform2754.DirectKernel.slice C.bits j values) := by
  simp only [column,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have has : (seen C (pairs F G)).testBit j = true := by
    rw [h.2,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  obtain ⟨x,hx,hj'⟩ := exists_entry has
  obtain ⟨v,eq,mem⟩ := pair_hit hx
  have key := (h.1 x hx).1
  have value := (h.1 _ mem).2
  change _root_.Uniform2754.DirectKernel.slice C.bits (C.locate x.1.code) values = v at value
  rw [hj'] at key value
  rw [key,value,eq]

theorem Catalog.four {C : Catalog} {P : Fin 4 → PartialPage} {v : Fin 4 → ℕ}
    (ok : ∀ c, ∀ j < C.size, source (P c) (C.key j) = some (_root_.Uniform2754.DirectKernel.slice C.bits j (v c)))
    (total : ∀ j < C.size, (∑ c, _root_.Uniform2754.DirectKernel.slice C.bits j (v c)) = C.amount j) :
    ∀ j < C.size, C.validAt (combine P) j := by
  intro j hj
  have agree : source (combine P) (C.key j) =
      sumFour (fun c => source (P c) (C.key j)) := by
    unfold source combine
    split <;> rfl
  have values : (fun c => source (P c) (C.key j)) = fun c => some (_root_.Uniform2754.DirectKernel.slice C.bits j (v c)) :=
    funext (fun c => ok c j hj)
  rw [validAt,agree,values]
  simp [sumFour,total j hj]

#print axioms Catalog.four
#print axioms Catalog.column_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Billing
