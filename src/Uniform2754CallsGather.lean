import Uniform2754CallsBind

/-! Read a finite family of pairwise disjoint address regions in a
single uniform physical table. Keep the complete vector for later joins. -/
namespace Uniform2754.Calls.Reader
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 300000

variable {K V A : Type} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [Fintype A]

def gather {n : ℕ} (D : Fin n → K → Prop) (x : ∀ i, Reader K V A (D i))
    (sep : ∀ i j k, D i k → D j k → i = j) :
    Reader K V (Fin n → A) (fun k => ∃ i, D i k) where
  get h i := (x i).get h
  localRead h g eq := by
    funext i
    exact (x i).localRead h g fun k hk => eq k ⟨i,hk⟩
  law := by
    induction n with
    | zero =>
      intro F
      have e (f : Fin 0 → A) : f = default := Subsingleton.elim _ _
      simp only [e,Fintype.expect_const]
    | succ n ih =>
      let t : Reader K V (Fin n → A) (fun k => ∃ i : Fin n, D i.succ k) :=
        ⟨fun h i => (x i.succ).get h,fun h g e => funext fun i =>
          (x i.succ).localRead _ _ fun k hk => e k ⟨i,hk⟩,
          ih (fun i => D i.succ) (fun i => x i.succ)
            (fun _ _ _ a b => Fin.succ_injective _ (sep _ _ _ a b))⟩
      have hd : ∀ k, D 0 k → (∃ i : Fin n, D i.succ k) → False := by
        rintro k h ⟨i,u⟩
        exact Fin.succ_ne_zero i (sep _ _ _ u h)
      intro F
      let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
      refine Eq.trans ?_ (((x 0).joint (fun _ => t) hd (F ∘ e)).trans (ex_equiv e F))
      refine expect_congr rfl fun h _ => ?_
      apply congrArg F
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [e,t,Fin.consEquiv]

#print axioms gather
end
end Uniform2754.Calls.Reader
