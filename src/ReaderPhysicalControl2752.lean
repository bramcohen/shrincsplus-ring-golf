import Uniform2752NonceLiveSource

/-! ReaderPhysicalControl2752.md. Compare the reached branch only. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Vectors
open Short2755.Primary.RootGame.FitsCert (P)
open MenuRisk (Width)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

abbrev LocalLabels (p : P) := Width.Labels (width p) Alphabet
abbrev ControlResult (p : P) := Option
  (((o : Owner p) → (t : Fin 6) → Rank p t → Prop) ×
   ((o : Owner p) → (t : Fin 6) → Option (Rank p t)))

def resultAt (p : P) (T : LocalLabels p) : ControlResult p :=
  if e : ∃ a : Reading p, a.2.2.Realized a.1 a.2.1 ∧
      vectorAt p (physicalZeros a.1 a.2.1 p) a.2.1 = T then
    some (e.choose.2.2.present,e.choose.2.2.pick)
  else none

variable {p : P} {L M : Vectors} {T U : LocalLabels p}

theorem stepOne {sk : ShrincsGolf.SecretKey} {q : ShrincsGolf.Hash}
    (table : vectorAt p (physicalZeros sk q p) q = T)
    (o : Owner p) (t : Fin 6) (i j : Rank p t)
    (eq : T o t 0 i = T o t 0 j) : T o t 1 i = T o t 1 j := by
  subst T
  unfold vectorAt labels at eq ⊢
  by_cases h : t.val < 2
  · simp only [dif_pos h,hValue,Fin.val_zero,Fin.val_one,trail,eval,
      List.foldr_nil,List.foldr_cons] at eq ⊢
    rw [eq]
  · simp only [dif_neg h,qValue,Fin.val_zero,Fin.val_one,trail,eval,
      List.foldr_nil,List.foldr_cons] at eq ⊢
    rw [eq]

theorem impossibleStep (o : Owner p) (t : Fin 6) (i j : Rank p t)
    (eq : T o t 0 i = T o t 0 j) (ne : T o t 1 i ≠ T o t 1 j) :
    resultAt p T = none := by
  unfold resultAt
  split
  · rename_i yes
    obtain ⟨a,_,table⟩ := yes
    exact (ne (stepOne (sk := a.1) (q := a.2.1) table o t i j eq)).elim
  · rfl

#print axioms stepOne
#print axioms impossibleStep

theorem resultEq (L : Vectors) (p : P) :
    resultAt p (L p) = if e : L.success p then
      some (e.choose.2.2.present,e.choose.2.2.pick) else none := rfl

theorem controlsOfResult (eq : resultAt p (L p) = resultAt p (M p)) :
    Installed.Controls L M p := by
  rw [resultEq,resultEq] at eq
  by_cases y : L.success p
  · rw [dif_pos y] at eq
    by_cases z : M.success p
    · rw [dif_pos z] at eq
      obtain ⟨live,pick⟩ := Prod.mk.inj (Option.some.inj eq)
      refine ⟨⟨fun _ => z,fun _ => y⟩,fun _ _ => ?_⟩
      unfold SameControl
      exact ⟨fun o t i => iff_of_eq (congrFun (congrFun (congrFun live o) t) i),
        fun o t => congrFun (congrFun pick o) t⟩
    · rw [dif_neg z] at eq
      contradiction
  · rw [dif_neg y] at eq
    have z : ¬ M.success p := by
      intro yes
      rw [dif_pos yes] at eq
      contradiction
    exact ⟨iff_of_false y z,fun a => (y a).elim⟩

inductive Plan (p : P) where
  | stop (out : ControlResult p)
  | ask (o : Owner p) (t : Fin 6) (i : Rank p t) (d : Fin 8) (next : Alphabet → Plan p)

namespace Plan
def run (T : LocalLabels p) : Plan p → ControlResult p
  | .stop out => out
  | .ask o t i d next => run T (next (T o t d i))

def covered (L : Vectors) (yes : L.success p) : Plan p → Prop
  | .stop _ => True
  | .ask o t i d next => yes.choose.2.2.present o t i ∧
      covered L yes (next (L p o t d i))

theorem transfer (a : Plan p) (yes : L.success p) (path : a.covered L yes)
    (agree : ∀ o t i, yes.choose.2.2.present o t i → ∀ d, T o t d i = L p o t d i) :
    a.run (L p) = a.run T := by
  induction a with
  | stop out => rfl
  | ask o t i d next ih =>
    rw [covered] at path
    rw [run,run,agree o t i path.1 d]
    exact ih _ path.2
end Plan

def ActiveTrace (L : Vectors) (p : P) (T : LocalLabels p) : Prop :=
  ∃ (a : Plan p) (yes : L.success p), a.covered L yes ∧
    a.run (L p) = resultAt p (L p) ∧ a.run T = resultAt p T

theorem ActiveTrace.transfer (e : ActiveTrace L p T)
    (agree : ∀ y : L.success p, ∀ o t i, y.choose.2.2.present o t i →
      ∀ d, T o t d i = L p o t d i) :
    resultAt p (L p) = resultAt p T := by
  obtain ⟨a,y,path,l,r⟩ := e
  exact l.symm.trans ((a.transfer y path (agree y)).trans r)

theorem controlsAt (eq : T = U)
    (left : ActiveTrace L p T) (right : ActiveTrace M p U ∨ M p = U)
    (x : ∀ y : L.success p, ∀ o t i, y.choose.2.2.present o t i →
      ∀ d, T o t d i = L p o t d i)
    (z : ∀ y : M.success p, ∀ o t i, y.choose.2.2.present o t i →
      ∀ d, U o t d i = M p o t d i) :
    Installed.Controls L M p := by
  have r : resultAt p (M p) = resultAt p U :=
    right.elim (fun a => a.transfer z) (congrArg (resultAt p))
  exact controlsOfResult ((left.transfer x).trans ((congrArg (resultAt p) eq).trans r.symm))

#print axioms resultEq
#print axioms controlsOfResult
#print axioms Plan.transfer
#print axioms ActiveTrace.transfer
#print axioms controlsAt
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Vectors
