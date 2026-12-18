import Uniform2754HighSourceBoxes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable {n : ℕ} {P Q : Bucket n → Prop}

structure Rule (P : Bucket n → Prop) where
  yes : Boxes n
  no : Boxes n
  pass : exactFamily yes P
  fail : exactFamily no (fun b => ¬P b)

def Rule.applyIff (p : Rule P) (e : ∀ b, P b ↔ Q b) : Rule Q :=
  (funext fun b => propext (e b)) ▸ p

def Rule.flip (p : Rule P) : Rule (fun b => ¬P b) :=
  ⟨p.no,p.yes,p.fail,by simpa using p.pass⟩

def Rule.both (p : Rule P) (q : Rule Q) : Rule (fun b => P b ∧ Q b) :=
  ⟨crossBoxes p.yes q.yes,p.no ∪ crossBoxes p.yes q.no,p.pass.cross q.pass,by
    have a := p.fail.union (p.pass.cross q.fail) (fun _ e f => e f.1)
    have e : (fun b => ¬P b ∨ P b ∧ ¬Q b) = (fun b => ¬(P b ∧ Q b)) := by
      funext b
      apply propext
      tauto
    rw [←e]
    exact a⟩

def Rule.either (p : Rule P) (q : Rule Q) : Rule (fun b => P b ∨ Q b) :=
  (p.flip.both q.flip).flip.applyIff (by intro b;tauto)

def unitRule (n : ℕ) : Rule (fun _ : Bucket n => True) :=
  ⟨{fun _ _ => True},∅,by simp [exactFamily,history],by simp [exactFamily]⟩

def atLabel (a : Fin n) (p : Ticket → Prop) : Rule (fun b => p (b a)) :=
  let H : Box n := fun j y => j=a → p y
  let G : Box n := fun j y => j=a → ¬p y
  ⟨{H},{G},by simp [exactFamily,H,history],by simp [exactFamily,G,history]⟩

def Rule.every {α : Type} (s : List α) (f : α → Bucket n → Prop)
    (w : ∀ a, Rule (f a)) : Rule (fun b => ∀ a ∈ s, f a b) :=
  match s with
  | [] => (unitRule n).applyIff (by simp)
  | a::l => ((w a).both (Rule.every l f w)).applyIff (by simp)

def Rule.some {α : Type} [Fintype α] (f : α → Bucket n → Prop)
    (w : ∀ a, Rule (f a)) : Rule (fun b => ∃ a, f a b) :=
  (Rule.every univ.toList (fun a b => ¬f a b) (fun a => (w a).flip)).flip.applyIff (by simp)
#print axioms Rule.some
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
