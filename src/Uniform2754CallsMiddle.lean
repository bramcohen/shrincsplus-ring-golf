import Uniform2754CallsTree
import Uniform2754CallsGate

/-! Bound intermediate collisions on the very same table as the search.
No independence between the failure event and its cost is used here. -/
namespace Uniform2754.Calls
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Ans Node merkleNodeOf rsd share_merkle)
noncomputable section
open scoped Classical
set_option maxHeartbeats 550000
set_option maxRecDepth 2300

theorem Fair.probability {A B : Type} [Fintype A] [Fintype B] {f : A → B}
    (h : Fair f) (P : B → Prop) : pr (fun a => P (f a)) = pr P := by
  unfold pr
  exact h (fun x => if P x then 1 else 0)

namespace Wire
private theorem split {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (P : A → Prop) (Q : B → Prop) {t : Fintype (A × B)} :
    @pr (A × B) t (fun x => P x.1 ∨ Q x.2) ≤ pr P + pr Q := by
  have e : t = instFintypeProd A B := Subsingleton.elim _ _
  subst t
  refine (pr_or _ _).trans ?_
  rw [pr_fst P,pr_snd Q]

def clash {m : ℕ} (c : Column m 7) : Prop :=
  ∃ j : Fin 7, ¬ Function.Injective (merkleNodeOf ∘ c j.succ)

def expense (m : ℕ) : ℝ := 7 * ((m*(m-1)/2 : ℕ) : ℝ) * (1/2^126)

private theorem project {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    [Nonempty V] [DecidableEq V] (i : I) : Fair (fun f : I → V => f i) := by
  let e : Unit ↪ I := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have h : Fair (fun f : I → V => f ∘ e) := Fair.restrict e
  exact h.comp (Fair.equiv (Equiv.funUnique Unit V))

theorem clash_bound (m : ℕ) : pr (@clash m) ≤ expense m := by
  let bad (v : Fin m → Ans) := ¬ Function.Injective (merkleNodeOf ∘ v)
  have one : pr bad ≤ ((m*(m-1)/2 : ℕ) : ℝ) * (1/2^126) := by
    have h := repeat_prob merkleNodeOf (1/2^126) (by positivity) share_merkle
      (m:=m) (Function.Embedding.refl (Fin m))
    refine le_trans (pr_mono ?_) h
    intro v b nd
    exact b (List.nodup_ofFn.mp nd)
  let test (i : Fin 7) (c : Column m 7) := bad (c i.succ)
  refine (pr_mono (Q:=fun c => ∃ i ∈ univ, test i c)
    (fun _ ⟨i,h⟩ => ⟨i,mem_univ _,h⟩)).trans ?_
  have h (i : Fin 7) (_ : i ∈ univ) : pr (test i) ≤ ((m*(m-1)/2 : ℕ) : ℝ) * (1/2^126) := by
    have u : Fair (fun c : Column m 7 => c i.succ) :=
      Fair.reindex (project (V:=Fin m → Ans) i.succ)
    exact (u.probability bad).le.trans one
  refine (pr_exists univ test _ h).trans ?_
  rw [card_univ,Fintype.card_fin,expense,mul_assoc]
  norm_num

variable (w : Width) (p : Place) (x : Bases)

def sideBad (a : Side w) := (clash a.1.1 ∨ clash a.1.2) ∨ clash a.2
def bundleBad (a : Bundle w) := sideBad w a.1.1 ∨ sideBad w a.1.2

def sideFee := expense 5 + expense 5 + expense (HSize w)

theorem side_bound : pr (sideBad w) ≤ sideFee w := by
  refine (split (fun a : Quarters => clash a.1 ∨ clash a.2) (@clash (HSize w))).trans ?_
  exact add_le_add ((split (@clash 5) (@clash 5)).trans (add_le_add (clash_bound 5)
    (clash_bound 5))) (clash_bound _)

theorem bundle_bound : pr (bundleBad w) ≤ sideFee w + sideFee w := by
  have e : Fair (fun a : Bundle w => a.1) :=
    Fair.reindex (show Fair (@Prod.fst (Both w) (Fin (rootCount w) → Ans)) from ex_fst)
  exact (e.probability (fun a => sideBad w a.1 ∨ sideBad w a.2)).le.trans
    ((split (sideBad w) (sideBad w)).trans (add_le_add (side_bound w) (side_bound w)))

def intermediate (h : Draw) :=
  ∃ i : Fin w.owners, let o := i.castLE (width_le w)
    bundleBad w ((raw p w o (x o).1 (x o).2).get h)

theorem middle_loss : pr (intermediate w p x) ≤ internalBudget w := by
  let bump (i : Fin w.owners) (h : Draw) :=
    let o := i.castLE (width_le w)
    bundleBad w ((raw p w o (x o).1 (x o).2).get h)
  have h (i : Fin w.owners) (_ : i ∈ univ) : pr (bump i) ≤ sideFee w + sideFee w := by
    let o := i.castLE (width_le w)
    let a := raw p w o (x o).1 (x o).2
    have law : Fair a.get := a.law
    exact (law.probability (bundleBad w)).le.trans (bundle_bound w)
  refine (pr_mono (Q:=fun t => ∃ i ∈ univ, bump i t)
    (fun _ ⟨i,b⟩ => ⟨i,mem_univ _,b⟩)).trans ((pr_exists univ bump _ h).trans ?_)
  rw [card_univ,Fintype.card_fin,internalBudget,←degree_count]
  unfold comparisons sideFee expense HSize
  push_cast
  exact le_of_eq (by ring)

#print axioms middle_loss
end Wire
end
end Uniform2754.Calls
