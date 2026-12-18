import Uniform2754OrdinaryHistoryProbeTree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Observe
variable {n : ℕ} {k : Fin 3} {j : ℕ} {r : Ticket} {P Q : Bucket n → Prop}
def Can (k : Fin 3) (j : ℕ) (r : Ticket) (P : Bucket n → Prop) :=
  ∀ y z : Tree n,∃ t : Tree n,∀ x,outcome k j r x t =
    if P x then outcome k j r x y else outcome k j r x z

theorem Can.neg (p : Can k j r P) : Can k j r fun x => ¬P x := by
  intro y z
  obtain ⟨t,e⟩ := p z y
  exact ⟨t,fun x => by simp [e]⟩

theorem Can.both (p : Can k j r P) (q : Can k j r Q) : Can k j r fun x => P x ∧ Q x := by
  intro y z
  obtain ⟨t,e⟩ := q y z
  obtain ⟨u,l⟩ := p t z
  exact ⟨u,fun x => by rw [l,e];by_cases h : P x <;> simp [h]⟩

theorem Can.either (p : Can k j r P) (q : Can k j r Q) : Can k j r fun x => P x ∨ Q x := by
  intro y z
  obtain ⟨t,e⟩ := q y z
  obtain ⟨u,l⟩ := p y t
  exact ⟨u,fun x => by rw [l,e];by_cases h : P x <;> simp [h]⟩

theorem Can.translate (p : Can k j r P) (e : ∀ x,P x ↔ Q x) : Can k j r Q :=
  (show P=Q from funext fun x => propext (e x)) ▸ p

theorem alwaysCan (b : Prop) : Can k j r (fun _ : Bucket n => b) := by
  intro y z
  by_cases e : b
  · exact ⟨y,fun _ => by simp [e]⟩
  exact ⟨z,fun _ => by simp [e]⟩

theorem canAll {I : Type} [Fintype I] [DecidableEq I] (U : I → Bucket n → Prop) (e : ∀ i,Can k j r (U i)) :
    Can k j r (fun x => ∀ i,U i x) := by
  suffices h : ∀ s : Finset I,Can k j r (fun x => ∀ i ∈ s,U i x) from
    (h univ).translate (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (alwaysCan (n:=n) (k:=k) (j:=j) (r:=r) True)
  | @insert a s ha ih => exact ((e a).both ih).translate (fun x => by simp)

def found (k : Fin 3) (j : ℕ) (r : Ticket) (x : Bucket n) (q : Atom) :=
  ∃ i,fires k j r (x i) q

theorem canFind (q : Atom) (e : allowedAtom q) :
    Can k j r (fun x : Bucket n => found k j r x q) := by
  have h (i : Fin n) : Can k j r (fun x : Bucket n => fires k j r (x i) q) := by
    intro y z
    exact ⟨.ask i ⟨q,e⟩ y z,fun x => by rw [outcome]⟩
  exact (canAll _ (fun i => (h i).neg)).neg.translate (fun x => by simp [found])

#print axioms canFind
end Observe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
