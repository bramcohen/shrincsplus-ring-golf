import Uniform2754ChainPrefixProofSparseNext
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
open Finset Contacts Paths _root_.Alias29.Radix
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000


abbrev Fine := List (Bool × Window × ℕ)
abbrev Pool := List (Bool × ℕ × ℕ × ℕ)

def fineFind (i : Bool) (w : Window) : Fine → Cell
  | [] => none
  | (a,y,z)::rs => if i=a ∧ w=y then some z else fineFind i w rs

def poolFind (i : Bool) (k r : ℕ) : Pool → Cell
  | [] => none
  | (a,b,c,z)::rs => if i=a ∧ k=b ∧ r=c then some z else poolFind i k r rs

def fromRows (F : Fine) (G : Pool) : PartialPage :=
  ⟨fun i w => fineFind i w F,fun i k r => poolFind i k r G⟩

theorem fromRowsOK {S : Sheet} (F : Fine) (G : Pool)
    (f : ∀ v ∈ F, S.kept v.1 v.2.1 = v.2.2)
    (g : ∀ v ∈ G, S.other v.1 v.2.1 v.2.2.1 = v.2.2.2) :
    Checks (fromRows F G) S := by
  constructor
  · intro i w
    change Sound (fineFind i w F) _
    induction F with
    | nil => exact fun _ h => nomatch h
    | cons v rs ih =>
      rcases v with ⟨a,y,z⟩
      simp only [fineFind]
      split
      · rename_i e
        obtain ⟨rfl,rfl⟩ := e
        rw [show S.kept i w = z from f _ (List.mem_cons_self ..)]
        exact literal _
      exact ih (fun v h => f v (List.mem_cons_of_mem _ h))
  intro i k r
  change Sound (poolFind i k r G) _
  induction G with
  | nil => exact fun _ h => nomatch h
  | cons v rs ih =>
    rcases v with ⟨a,b,c,z⟩
    simp only [poolFind]
    split
    · rename_i e
      obtain ⟨rfl,rfl,rfl⟩ := e
      rw [show S.other i k r = z from g _ (List.mem_cons_self ..)]
      exact literal _
    exact ih (fun v h => g v (List.mem_cons_of_mem _ h))

def accept (P : PartialPage) (F : Fine) (G : Pool) : Bool :=
  F.all (fun v => P.kept v.1 v.2.1 == some v.2.2) &&
  G.all (fun v => P.other v.1 v.2.1 v.2.2.1 == some v.2.2.2)

theorem storeRows {P : PartialPage} {S : Sheet} (h : Checks P S) {F : Fine} {G : Pool}
    (ok : accept P F G = true) : Checks (fromRows F G) S := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  exact fromRowsOK F G (fun v m => h.left _ _ _ (ok.1 v m)) (fun v m => h.right _ _ _ _ (ok.2 v m))

#print axioms storeRows
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
