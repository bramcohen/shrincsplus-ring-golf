import Uniform2754ChainLateProofDpLedger

/-! The four allowed mask updates at a census date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {I : Type} [DecidableEq I] {A : ℕ → Finset I} {b t : ℕ} {V : Finset I}

def Update (M E V : Finset I) (test pad : ℕ) : Prop :=
  (test = 3 ∧ E = ∅) ∨
  (∃ i, E = {i} ∧ i ∉ M ∧ ((test = 0 ∧ i ∉ V) ∨ (test = 1 ∧ i ∈ V))) ∨
  (test = 2 ∧ pad = E.card ∧ E ⊆ V ∧ M ∩ V ⊆ E)

theorem word_stable {U : Finset I} (off : Disjoint U (A t)) :
    (maskList (wordAt A b t) U).Perm (maskList (wordAt A b (t+1)) U) := by
  apply restrict_masks
  intro i hi
  rw [wordAt,if_neg (fun h => disjoint_left.mp off hi h.2)]

theorem word_new (eq : t/4 = b) {i : I} (mem : i ∈ A t) (out : i ∉ tracked A b t) :
    wordAt A b (t+1) i = dateMask t := by
  rw [wordAt,if_pos ⟨eq,mem⟩,word_zero A b out,Nat.zero_or]

theorem update_masks (eq : t/4 = b) {test pad : ℕ}
    (h : Update (tracked A b t) (A t) V test pad) :
    let M := tracked A b t
    let m := wordAt A b t
    let p := stepMasks (dateMask t) test pad (maskList m (M ∩ V)) (maskList m (M \ V))
    p.1.Perm (maskList (wordAt A b (t+1)) (tracked A b (t+1) ∩ V)) ∧
    p.2.Perm (maskList (wordAt A b (t+1)) (tracked A b (t+1) \ V)) := by
  let M := tracked A b t
  let g := wordAt A b (t+1)
  have next : tracked A b (t+1) = M ∪ A t := by rw [tracked,if_pos eq]
  rw [next]
  rcases h with ⟨rfl,empty⟩|⟨i,single,out,mode⟩|⟨rfl,rfl,sub,old⟩
  · rw [empty,union_empty]
    exact ⟨word_stable (by rw [empty];simp),word_stable (by rw [empty];simp)⟩
  · have e := word_new eq (show i ∈ A t by rw [single];simp) out
    have no : i ∉ M := out
    have l := word_stable (b:=b) (U:=M ∩ V) (show Disjoint (M ∩ V) (A t) by simp [single,no])
    have r := word_stable (b:=b) (U:=M \ V) (show Disjoint (M \ V) (A t) by simp [single,no])
    rw [single]
    rcases mode with ⟨rfl,off⟩|⟨rfl,on⟩
    · have a : (M ∪ {i}) ∩ V = M ∩ V := by
        ext q; by_cases h : q = i <;> simp [h,off]
      have c : (M ∪ {i}) \ V = insert i (M \ V) := by
        ext q; by_cases h : q = i <;> simp [h,off]
      rw [a,c]
      have p := mask_fresh g (S:=M \ V) (i:=i) (by simp [no])
      change g i = _ at e
      rw [e] at p
      exact ⟨l,(r.cons _).trans p⟩
    · have a : (M ∪ {i}) ∩ V = insert i (M ∩ V) := by
        ext q; by_cases h : q = i <;> simp [h,on]
      have c : (M ∪ {i}) \ V = M \ V := by
        ext q; by_cases h : q = i <;> simp [h,on]
      rw [a,c]
      have p := mask_fresh g (S:=M ∩ V) (i:=i) (by simp [no])
      change g i = _ at e
      rw [e] at p
      exact ⟨(l.cons _).trans p,r⟩
  · have a : (M ∪ A t) ∩ V = A t := by
      rw [union_inter_distrib_right,inter_eq_left.mpr sub,union_eq_right.mpr old]
    have c : (M ∪ A t) \ V = M \ V := by
      ext i
      have h : i ∈ A t → i ∈ V := fun hi => sub hi
      simp only [mem_sdiff,mem_union]; tauto
    rw [a,c]
    constructor
    · apply mask_padded _ _ _ old
      · intro i hi
        exact (if_pos (show t/4 = b ∧ i ∈ A t from ⟨eq,old hi⟩) :
          (if t/4 = b ∧ i ∈ A t then wordAt A b t i ||| dateMask t else wordAt A b t i) = _).symm
      · intro i hi
        obtain ⟨m,out⟩ := mem_sdiff.mp hi
        exact word_new eq m (fun h => out (mem_inter.mpr ⟨h,sub m⟩))
    · exact word_stable (disjoint_left.mpr fun _ u m => (mem_sdiff.mp u).2 (sub m))

#print axioms update_masks
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
