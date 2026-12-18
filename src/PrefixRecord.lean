import RootCountAppend
namespace Short2755.Primary.RootGame.CountCert
open Distinct FitsCert ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def tracks {n : ℕ} (B : Bucket n) (xs : List Choice) : Prop :=
  n = xs.length ∧ (n ≤ 28 → ∀ y ∈ xs, y ∈ Set.range B)

theorem castTrack {n m : ℕ} (h : n = m) (B : Bucket n) (xs : List Choice) :
    tracks (Equiv.cast (congrArg Bucket h) B : Bucket m) xs ↔ tracks B xs := by
  subst m
  rfl

theorem appendTrack {n : ℕ} (B : Bucket n) (xs : List Choice) (h : tracks B xs) (x : Choice) :
    tracks (append n (B,x) : Bucket (n+1)) (x::xs) := by
  refine ⟨by simp [h.1],?_⟩
  intro small y hy
  have lt : n < 28 := by omega
  have e : (FitsCert.code n).val+1 = (FitsCert.code (n+1)).val := by
    simp [FitsCert.code,lt.le,small]
  have sur : ∀ i : Fin ((FitsCert.code n).val+1),
      Fin.snoc (α:=fun _ : Fin ((FitsCert.code n).val+1) => Choice) B x i ∈ Set.range (append n (B,x)) := by
    intro i
    refine ⟨finCongr e i,?_⟩
    rw [append,dif_pos lt]
    change Fin.snoc (α:=fun _ : Fin ((FitsCert.code n).val+1) => Choice) B x ((finCongr e).symm (finCongr e i)) = _
    rw [Equiv.symm_apply_apply]
  rcases List.mem_cons.mp hy with rfl|m
  · simpa using sur (Fin.last _)
  obtain ⟨i,rfl⟩ := h.2 lt.le y m
  simpa using sur i.castSucc

variable {J : Type} [DecidableEq J]

theorem insertTrack (c : J → ℕ) (H : Body c) (j k : J) (x : Choice)
    (xs : List Choice) (h : tracks (H j) xs) :
    tracks (insertAt c k H x j) (if k = j then x::xs else xs) := by
  have e : after c k (insertAt c k H x) =
      ((before c k (H,x)).1,append (c k) (before c k (H,x)).2) :=
    (after c k).apply_symm_apply _
  by_cases eq : k = j
  · subst k
    rw [if_pos rfl]
    have g := congrArg Prod.snd e
    have d : tick c j j = c j + 1 := by simp [tick]
    change Equiv.cast (congrArg Bucket d) (insertAt c j H x j) = append (c j) (H j,x) at g
    rw [←castTrack d,g]
    exact appendTrack _ _ h _
  · rw [if_neg eq]
    have g := congrArg (fun z => z.1 (⟨j,Ne.symm eq⟩ : {i // i ≠ k})) e
    have d : tick c k j = c j := by simp [tick,eq]
    change Equiv.cast (congrArg Bucket d) (insertAt c k H x j) = H j at g
    rw [←castTrack d,g]
    exact h
#print axioms insertTrack
end
end Short2755.Primary.RootGame.CountCert
