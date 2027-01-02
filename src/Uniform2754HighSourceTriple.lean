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

section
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

section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable (k : Fin 3) (n : ℕ) (x : Ticket) (i h : ℕ)

def blocksSite (z : ℤ) (y : Ticket) :=
  (firstFrame k x i).blocked (Event.tapes k (fun _ : Unit => y)) (i+1) h z

def siteRule (z : ℤ) : Rule (fun b : Bucket n =>
    (firstFrame k x i).blocked (Event.tapes k b) (i+1) h z) :=
  (request n (blocksSite k x i h z)).applyIff (by
    intro b
    constructor
    · rintro ⟨a,j,l,u,_,p,t⟩
      exact ⟨j,l,u,a,p,t⟩
    rintro ⟨j,l,u,a,p,t⟩
    exact ⟨a,j,l,u,(),p,t⟩)

def coverRule : Rule (fun b : Bucket n => completeAt k b x i h) :=
  (Rule.every (Ico 0 (size h)).toList _ (siteRule k n x i h)).applyIff (by
    intro b
    simp only [completeAt,mem_toList,mem_Ico]
    exact ⟨fun f z l r => f z ⟨l,r⟩,fun f z g => f z g.1 g.2⟩)

def wholeRule (hi : i<44) : Rule (fun b : Bucket n => whole i h k n b x) :=
  (deepRule k n x i hi).both (coverRule k n x i h)

def partialRule (hi : i<44) : Rule (fun b : Bucket n => partialAt i h k n b x) :=
  (deepRule k n x i hi).both (coverRule k n x i h).flip

theorem fullPrices (hi : i<44) :
    occurrenceCost (deepAt i) k n = Load.unitCap k * avg (fun y =>
      priceBoxes (wholeRule k n y i h hi).yes + priceBoxes (partialRule k n y i h hi).yes) := by
  rw [partition k n i h,targetCost,targetCost,←mul_add,←avgPlus]
  apply congrArg (fun f => Load.unitCap k * avg f)
  funext y
  exact congrArg₂ (· + ·) (wholeRule k n y i h hi).pass.total
    (partialRule k n y i h hi).pass.total
#print axioms fullPrices
end

variable (k : Fin 3) (n : ℕ) (x : Ticket) (i : ℕ)

def suffix (b : Bucket n) := (∀ t, i<t → t<44 → Event.valid k b x t) ∧
   Guard (Event.terminal k ∘ b) (Event.terminal k x)

def suffixRule : Rule (suffix k n x i) :=
  ((Rule.every (Ioo i 44).toList _ (validRule k n x)).both (guardRule k n x)).applyIff
    (by intro b;simp [suffix])

def occupied (z : Cover.Tile) (y : Ticket) :=
  (firstFrame k x i).atSite z.1 ((Event.path k y).site (i+1+z.1)) (1024+z.2)

def routeRule (r : List Cover.Tile) : Rule (fun b : Bucket n =>
    ∀ z ∈ r, ∃ a, occupied k x i z (b a)) :=
  Rule.every r (fun z b => ∃ a, occupied k x i z (b a))
    (fun z => request n (occupied k x i z))

def triplePresent (b : Bucket n) := ∃ r ∈ Cover.triples, ∀ z ∈ r, ∃ a, occupied k x i z (b a)

def threeRule : Rule (triplePresent k n x i) :=
  (Rule.every Cover.triples
    (fun r b => ¬∀ z ∈ r, ∃ a, occupied k x i z (b a))
    (fun r => (routeRule k n x i r).flip)).flip.applyIff
    (by intro b;simp only [triplePresent];push Not;rfl)

def threeJoined (b : Bucket n) :=
  First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i ∧
  triplePresent k n x i b ∧ suffix k n x i b

def joinedThreeRule (hi : i<44) : Rule (threeJoined k n x i) :=
  (firstRule k n x i hi).both ((threeRule k n x i).both (suffixRule k n x i))

def selectedThree (i h : ℕ) (hh : h≤11) : Occurrence :=
  fun k n b x => whole i h k n b x ∧ (selected k n i h hh x b).length=3

theorem tripleNecessary (b : Bucket n) {h : ℕ} (hh : h≤11) (lo : 2≤h)
    (e : selectedThree i h hh k n b x) : threeJoined k n x i b := by
  refine ⟨e.1.1.2,?_,fun t _ l => e.1.1.1.1 t l,e.1.1.1.2⟩
  have len := e.2
  rw [selected,dif_pos e.1] at len
  obtain ⟨w,_,g⟩ := (physicalShapes k n i h x b e.1 hh).choose_spec
  refine ⟨_,Cover.triple w hh lo len,?_⟩
  intro z m
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨q.key,g q mem⟩

theorem tripleBound (hi : i<44) {h : ℕ} (hh : h≤11) (lo : 2≤h) :
    occurrenceCost (selectedThree i h hh) k n ≤
      Load.unitCap k * avg (fun y => priceBoxes (joinedThreeRule k n y i hi).yes) := by
  rw [targetCost]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  exact (probMono (fun b e => tripleNecessary k n y i b hh lo e)).trans_eq
    (joinedThreeRule k n y i hi).pass.total
#print axioms tripleBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
