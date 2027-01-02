import Uniform2754HighSourceEnumeration
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

section
abbrev Box (n : ℕ) := Fin n → Ticket → Prop
abbrev Boxes (n : ℕ) := Finset (Box n)
variable {n : ℕ}

def exactFamily (s : Boxes n) (P : Bucket n → Prop) :=
  (∀ b, P b ↔ ∃ H ∈ s, history H b) ∧
  (∀ b H G, H ∈ s → G ∈ s → history H b → history G b → H=G)

def meetBox (H G : Box n) : Box n := fun a y => H a y ∧ G a y
def crossBoxes (s t : Boxes n) : Boxes n := (s ×ˢ t).image (fun z => meetBox z.1 z.2)

theorem meetHistory (H G : Box n) (b : Bucket n) :
    history (meetBox H G) b ↔ history H b ∧ history G b :=
  ⟨fun u => ⟨fun a => (u a).1,fun a => (u a).2⟩,fun u a => ⟨u.1 a,u.2 a⟩⟩

variable {s t : Boxes n} {P Q : Bucket n → Prop}
theorem exactFamily.cross (p : exactFamily s P) (q : exactFamily t Q) :
    exactFamily (crossBoxes s t) (fun b => P b ∧ Q b) := by
  constructor
  · intro b
    simp only [p.1,q.1]
    constructor
    · rintro ⟨⟨H,h,a⟩,G,g,d⟩
      exact ⟨_,mem_image.mpr ⟨(H,G),mem_product.mpr ⟨h,g⟩,rfl⟩,(meetHistory H G b).mpr ⟨a,d⟩⟩
    rintro ⟨u,m,e⟩
    obtain ⟨⟨H,G⟩,f,rfl⟩ := mem_image.mp m
    exact ⟨⟨H,(mem_product.mp f).1,((meetHistory H G b).mp e).1⟩,
           ⟨G,(mem_product.mp f).2,((meetHistory H G b).mp e).2⟩⟩
  intro b u v a d e f
  obtain ⟨⟨H,G⟩,w,rfl⟩ := mem_image.mp a
  obtain ⟨⟨J,K⟩,y,rfl⟩ := mem_image.mp d
  obtain ⟨p₁,p₂⟩ := (meetHistory H G b).mp e
  obtain ⟨q₁,q₂⟩ := (meetHistory J K b).mp f
  exact congrArg₂ meetBox (p.2 b H J (mem_product.mp w).1 (mem_product.mp y).1 p₁ q₁)
    (q.2 b G K (mem_product.mp w).2 (mem_product.mp y).2 p₂ q₂)

theorem exactFamily.union (p : exactFamily s P) (q : exactFamily t Q)
    (apart : ∀ b, P b → Q b → False) :
    exactFamily (s ∪ t) (fun b => P b ∨ Q b) := by
  constructor
  · intro b
    simp only [p.1,q.1,mem_union,or_and_right,exists_or]
  intro b H G h g u v
  rcases mem_union.mp h with a|a <;> rcases mem_union.mp g with d|d
  · exact p.2 b H G a d u v
  · exact (apart b ((p.1 b).mpr ⟨H,a,u⟩) ((q.1 b).mpr ⟨G,d,v⟩)).elim
  · exact (apart b ((p.1 b).mpr ⟨G,d,v⟩) ((q.1 b).mpr ⟨H,a,u⟩)).elim
  · exact q.2 b H G a d u v
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
