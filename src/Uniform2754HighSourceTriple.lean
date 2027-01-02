import Uniform2754HighSourceRule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
section
section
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
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
