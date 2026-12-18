import Uniform2754HighSourceEnumeration
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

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
#print axioms exactFamily.union
#print axioms exactFamily.cross
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
