import Uniform2754HighSourceContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable {n : ℕ} {P Q : Bucket n → Prop}
def readsTo (t : ℕ) (p : Ticket → Prop) :=
  ∀ u, t≤u → ∀ m y (b : Bits m), p y ↔ p (Wide.replace y u b)

def readsBoxes (t : Fin n → ℕ) (s : Boxes n) := ∀ H ∈ s, ∀ a, readsTo (t a) (H a)
def reads (t : Fin n → ℕ) (p : Rule P) := readsBoxes t p.yes ∧ readsBoxes t p.no

variable {t : Fin n → ℕ} {p : Rule P} {q : Rule Q}
theorem readsBoxes.meet {s w : Boxes n} (a : readsBoxes t s) (b : readsBoxes t w) :
    readsBoxes t (crossBoxes s w) := by
  intro H h i u d m y z
  obtain ⟨⟨A,B⟩,v,rfl⟩ := mem_image.mp h
  exact and_congr (a A (mem_product.mp v).1 i u d m y z)
    (b B (mem_product.mp v).2 i u d m y z)

theorem readsBoxes.plus {s w : Boxes n} (a : readsBoxes t s) (b : readsBoxes t w) :
    readsBoxes t (s ∪ w) := fun H h => (mem_union.mp h).elim (a H) (b H)

theorem reads.cast (a : reads t p) (e : ∀ b, P b ↔ Q b) : reads t (p.applyIff e) := by
  have eq := funext fun b => propext (e b)
  subst Q
  exact a

theorem reads.flip (a : reads t p) : reads t p.flip := ⟨a.2,a.1⟩
theorem reads.both (a : reads t p) (b : reads t q) : reads t (p.both q) :=
  ⟨a.1.meet b.1,a.2.plus (a.1.meet b.2)⟩
theorem reads.either (a : reads t p) (b : reads t q) : reads t (p.either q) :=
  (a.flip.both b.flip).flip.cast _

theorem readsAt (a : Fin n) (f : Ticket → Prop) (h : readsTo (t a) f) :
    reads t (atLabel a f) := by
  constructor <;> intro H m j u hu d y z <;> rw [mem_singleton.mp m]
  · apply imp_congr_right
    intro e
    subst j
    exact h u hu d y z
  apply imp_congr_right
  intro e
  subst j
  exact not_congr (h u hu d y z)

theorem readsEvery {α : Type} (s : List α) (f : α → Bucket n → Prop)
    (w : ∀ a, Rule (f a)) (h : ∀ a ∈ s, reads t (w a)) :
    reads t (Rule.every s f w) := by
  induction s with
  | nil =>
    rw [Rule.every]
    apply reads.cast
    simp [reads,readsBoxes,unitRule,readsTo]
  | cons a l ih =>
    rw [Rule.every]
    exact ((h a (by simp)).both (ih (fun j m => h j (by simp [m])))).cast _

theorem readsRequest (f : Ticket → Prop) (h : ∀ a, readsTo (t a) f) :
    reads t (request n f) := by
  unfold request Rule.some
  apply reads.cast
  apply reads.flip
  exact readsEvery _ _ _ (fun a _ => (readsAt a f (h a)).flip)
#print axioms readsRequest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
