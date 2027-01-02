import Uniform2754HighSourceEnumeration
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
section
section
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
#print axioms exactFamily.union
#print axioms exactFamily.cross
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
#print axioms Rule.some
end

section
variable (k : Fin 3) (n : ℕ) (x : Ticket)

def request (p : Ticket → Prop) : Rule (fun b : Bucket n => ∃ a, p (b a)) :=
  Rule.some (fun a b => p (b a)) (fun a => atLabel a p)

def Rule.bits (f : Bool → Bucket n → Prop) (w : ∀ c, Rule (f c)) :
    Rule (fun b => ∀ c, f c b) :=
  ((w false).both (w true)).applyIff (by simp)

def visitRule (t : ℕ) (s : Site) : Rule (fun b : Bucket n => Visited (Event.tapes k b) t s) :=
  request n (fun y => (Event.path k y).site t=s)

def sentRule (t : ℕ) (s : Site) : Rule (fun b : Bucket n => Sent (Event.tapes k b) t s) :=
  request n (fun y => Sibling (Event.path k y) t=s)

def sendRule (t : ℕ) : Rule (fun b : Bucket n => GoodSend (Event.tapes k b) (Event.path k x)
    (Event.digits ∘ b) (Event.digits x) t) :=
  request n (fun y => Sibling (Event.path k y) t=Sibling (Event.path k x) t ∧
    Event.digits x t ≤ Event.digits y t)

def shallowRule (t : ℕ) : Rule (fun b : Bucket n =>
    Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t ∨
    Immediate (Event.tapes k b) (Event.path k x) t) :=
  let s := Sibling (Event.path k x) t
  ((visitRule k n (t+1) s).either (sendRule k n x t)).either
    (Rule.bits n (fun c b => ∃ a, Pair ((Event.path k (b a)).site (t+1)) (step s c))
      (fun c => request n (fun y => Pair ((Event.path k y).site (t+1)) (step s c))))

def joinedRule : ∀ (h t : ℕ) (s : Site), Rule (fun b : Bucket n =>
    Joined (Event.tapes k b) h t s)
  | 0,t,s => (visitRule k n t s).applyIff (by simp [Contacts.Joined])
  | h+1,t,s => (Rule.bits n (fun c b => Joined (Event.tapes k b) h (t+1) (step s c) ∨
      Sent (Event.tapes k b) t (step s c))
      (fun c => (joinedRule h (t+1) (step s c)).either (sentRule k n t (step s c)))).applyIff
      (by intro b;rw [Contacts.Joined])

def validRule (t : ℕ) : Rule (fun b : Bucket n => Event.valid k b x t) :=
  (joinedRule k n (45-t) (t+1) (Sibling (Event.path k x) t)).either (sendRule k n x t)

#print axioms shallowRule
#print axioms validRule
end

variable (k : Fin 3) (n : ℕ) (x : Ticket)
def guardRule : Rule (fun b : Bucket n => Guard (Event.terminal k ∘ b) (Event.terminal k x)) :=
  let E := Event.terminal k x
  (request n (fun y => GuardS (Event.terminal k y) E)).both
    ((request n (fun y => GuardT (Event.terminal k y) E)).both
      ((request n (fun y => GuardR (Event.terminal k y) E)).either
        (Rule.bits n (fun c b => ∃ a, GuardX (Event.terminal k (b a)) E c)
          (fun c => request n (fun y => GuardX (Event.terminal k y) E c)))))

def priorRule (i : ℕ) := Rule.every (List.range i) _ (shallowRule k n x)
def allValidRule := Rule.every (List.range 44) _ (validRule k n x)

def firstRule (i : ℕ) (hi : i<44) : Rule (fun b : Bucket n =>
    First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i) :=
  ((priorRule k n x i).both (shallowRule k n x i).flip).applyIff (by
    intro b
    simp only [First,hi,List.mem_range]
    tauto)

def deepRule (i : ℕ) (hi : i<44) : Rule (fun b : Bucket n => deepAt i k n b x) :=
  (((allValidRule k n x).both (guardRule k n x)).both (firstRule k n x i hi)).applyIff
    (by intro b;simp only [List.mem_range,deepAt,Event.regular])
#print axioms deepRule
end

variable {n : ℕ} {P : Bucket n → Prop} {s : Boxes n}

def priceBoxes (s : Boxes n) := ∑ H ∈ s, ∏ a, probability (H a)

theorem exactFamily.total (p : exactFamily s P) : probability P = priceBoxes s := by
  have e (b : Bucket n) : Masks.ind (P b) = ∑ H ∈ s, Masks.ind (history H b) := by
    by_cases f : P b
    · obtain ⟨H,m,u⟩ := (p.1 b).mp f
      rw [sum_eq_single H]
      · simp only [Masks.ind,if_pos f,if_pos u]
      · intro J d j
        exact if_neg (fun v => j (p.2 b J H d m v u))
      · exact fun d => (d m).elim
    rw [show Masks.ind (P b)=0 from if_neg f]
    exact (sum_eq_zero (fun H m => if_neg (fun h => f ((p.1 b).mpr ⟨H,m,h⟩)))).symm
  unfold priceBoxes
  simp_rw [←historyProb]
  unfold probability avg
  simp_rw [e]
  rw [sum_comm,Finset.sum_div]

theorem priceDeep (k : Fin 3) (n i : ℕ) (hi : i<44) :
    occurrenceCost (deepAt i) k n =
      Load.unitCap k * avg (fun x => priceBoxes (deepRule k n x i hi).yes) := by
  rw [targetCost]
  exact congrArg (fun f => Load.unitCap k * avg f)
    (funext fun x => (deepRule k n x i hi).pass.total)
#print axioms priceDeep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
