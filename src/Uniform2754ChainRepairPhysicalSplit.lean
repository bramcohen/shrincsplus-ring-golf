import Uniform2754ChainRepairPhysicalBuckets
import Uniform2754ChainRepairPhysicalStamps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid

def splitMarks (M : Finset I) : Stamps I → Stamps I
  | [] => []
  | (v,U)::xs => (v,U∩M)::(v,U\M)::splitMarks M xs

def stType (X : Stamps I) : Sizes := X.map fun p => (decide p.1.now,p.2.card)
def names (X : Stamps I) := X.map Prod.snd

theorem splitRead (M : Finset I) (i : I) (xs : Stamps I) :
    Hybrid.stamped i (splitMarks M xs) = Hybrid.stamped i xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v,U⟩ := x
    by_cases a : i∈U <;> by_cases b : i∈M <;> simp [splitMarks,Hybrid.stamped,ih,a,b]

theorem names_eq {xs ys : Stamps I} {M N : Finset I}
    (h : names (splitMarks M xs) = names (splitMarks N ys)) :
    names xs=names ys ∧ ∀ i, Hybrid.stamped i xs ≠ [] → (i∈M ↔ i∈N) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [names,splitMarks,Hybrid.stamped] at h ⊢
  | cons x xs ih =>
    obtain ⟨v,U⟩ := x
    cases ys with
    | nil => simp [names,splitMarks] at h
    | cons y ys =>
      obtain ⟨w,V⟩ := y
      simp only [names,splitMarks,List.map_cons,List.cons.injEq] at h
      obtain ⟨e,f,g⟩ := h
      obtain ⟨z,l⟩ := ih g
      have uv : U=V := by
        ext i
        have a := Finset.ext_iff.mp e i
        have b := Finset.ext_iff.mp f i
        simp only [mem_inter,mem_sdiff] at a b
        tauto
      subst V
      refine ⟨congrArg (List.cons U) z,?_⟩
      intro i hi
      by_cases t : i∈U
      · simpa [t] using (Finset.ext_iff.mp e i)
      exact l i (by simpa [Hybrid.stamped,t] using hi)
#print axioms names_eq
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

