import Uniform2754HighSourceJointFuture
import Uniform2754HighSourceJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000
section
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
inductive Seat where
  | A | B | C
def atSeat {α : Type} (m : α × α × α) : Seat → α
  | .A => m.1 | .B => m.2.1 | .C => m.2.2

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
def prep := atSeat (P.A,P.B,P.C)
def atStop (a : Seat) : Stop → Ticket → Prop
  | none => prep P a
  | some (d,r) => pin k t d r (prep P a)

def aux : Stop → ℚ
  | none => 1/2048
  | some _ => 1

theorem stopFee (a : Seat) (x : Stop) :
    aux x * probability (atStop P a x) = atSeat (costs P x) a := by
  cases x with
  | none =>
    cases a <;> simp only [aux,atStop,prep,atSeat,costs,bill,Prefix.fees,Nat.cast_one] <;> ring
  | some p =>
    obtain ⟨d,r⟩ := p
    cases a <;> simp only [aux,atStop,prep,atSeat,costs,one_mul]

structure Plan (t : ℕ) where
  stop : Stop
  rel : Release
  time : ∀ d r, stop=some (d,r) → rel.time.val=t+d
  enough : t+2≤rel.time.val

def shown (k : Fin 3) (u : Plan t) (a : Ticket) : Option Trace :=
  u.stop.map fun _ => observe u.rel k a

def fresh (u : Plan t) (a : Ticket) : Option Trace :=
  u.stop.map fun p => readFrom u.rel p.2 a

theorem stopTrace (u : Plan t) (a : Seat) (x y : Ticket) (h : atStop P a u.stop x)
    (e : holds u.rel.prev u.rel.cut y x) : shown k u x=fresh u y := by
  unfold shown fresh
  cases q : u.stop with
  | none => rfl
  | some z =>
    obtain ⟨d,r⟩ := z
    rw [q] at h
    have g : (Event.path k x).site u.rel.time.val=r := by rw [u.time d r q]; exact h.2
    exact congrArg some (sameTrace u.rel k g e)

def keeps := ∀ (u : Plan t) (a : Seat) (x y : Ticket),
    known u.rel.time u.rel.cut x y → (prep P a x ↔ prep P a y)

theorem stopPast (p : keeps P) (u : Plan t) (a : Seat) (x y : Ticket)
    (e : known u.rel.time u.rel.cut x y) : atStop P a u.stop x ↔ atStop P a u.stop y := by
  cases q : u.stop with
  | none => exact p u a x y e
  | some z =>
    obtain ⟨d,r⟩ := z
    simp only [atStop,pin,p u a x y e,←u.time d r q,knownSite k e _ le_rfl]

theorem startPast : keeps (starts s f k t) := by
  intro u a x y e
  have b := u.enough
  have h : s.a ≤ 1 := by cases s <;> decide
  have l : s.b ≤ 1 := by cases s <;> decide
  cases a <;> simp only [prep,atSeat,starts,marker]
  · rw [knownSite k e (t+s.a) (by omega)]
  · rw [knownSite k e (t+1) (by omega)]
  · rw [knownSite k e (t+(s.b+1)) (by omega)]
#print axioms stopTrace
#print axioms startPast
end

section
section
section
section
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
    (U : Fin 3 → Plan t) (T : (Fin 3 → Option Trace) → Prop)

def continuationFee :=
  probability (fun x : Bucket 3 => T (fun i => fresh (U i) (x i)))

def scaled (a b c : Seat) :=
  let g : Fin 3 → Seat := ![a,b,c]
  (∏ i, aux (U i).stop) * probability (fun x : Bucket 3 =>
    history (fun i => atStop P (g i) (U i).stop) x ∧ T (fun i => shown k (U i) (x i)))

theorem scaledEq (p : keeps P) (a b c : Seat) :
    scaled P U T a b c =
      atSeat (costs P (U 0).stop) a * atSeat (costs P (U 1).stop) b *
      atSeat (costs P (U 2).stop) c * continuationFee U T := by
  let g : Fin 3 → Seat := ![a,b,c]
  let H := fun i => atStop P (g i) (U i).stop
  have q := separate (fun i => (U i).rel) H
    (fun x => T (fun i => shown k (U i) (x i)))
    (fun y => T (fun i => fresh (U i) (y i)))
    (fun i x y e => stopPast P p (U i) (g i) x y e)
    (fun x y h e => iff_of_eq (congrArg T (funext fun i =>
      stopTrace P (U i) (g i) (x i) (y i) (h i) (e i))))
  change (∏ i, aux (U i).stop) * probability (fun x => history H x ∧
    T (fun i => shown k (U i) (x i))) = _
  rw [q,←mul_assoc,←Finset.prod_mul_distrib,Fin.prod_univ_three]
  simp only [H,stopFee]
  rfl

open Seat
def sumSeats :=
  scaled P U T .A .B .C + scaled P U T .A .C .B + scaled P U T .B .A .C +
  scaled P U T .B .C .A + scaled P U T .C .A .B + scaled P U T .C .B .A

theorem assigned (p : keeps P) :
    sumSeats P U T = total (costs P (U 0).stop) (costs P (U 1).stop) (costs P (U 2).stop) *
      continuationFee U T := by
  simp only [sumSeats,scaledEq P U T p,atSeat,total]
  ring
#print axioms assigned
end

open Contacts Batch Finset
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
    (U : Fin 3 → Plan t) (T : (Fin 3 → Option Trace) → Prop)
    {lag i j l : ℕ}

def normalized (i j l : ℕ) := (scale i j l:ℚ) * sumSeats P U T / 6

theorem priceRoles (h : keeps P)
    (a : suitable P lag i j l 0 (U 0).stop) (b : suitable P lag i j l 1 (U 1).stop)
    (c : suitable P lag i j l 2 (U 2).stop) :
    normalized P U T i j l ≤
    prior P * charge s lag i j l / (6*2048^3) * continuationFee U T := by
  unfold normalized
  rw [assigned P U T h,←mul_assoc,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (fixedRoles P a b c) (probNN _)

theorem sumPrices {α : Type} (F : Finset α) (w : α → ℚ)
    (L : α → Fin 3 → Plan t) (A : α → (Fin 3 → Option Trace) → Prop)
    (h : keeps P) (m : ∀ x ∈ F, 0 ≤ w x)
    (p : ∀ x ∈ F, ∀ u : Fin 3, suitable P lag i j l u.val (L x u).stop) :
    (∑ x ∈ F, w x * normalized P (L x) (A x) i j l) ≤
    prior P * charge s lag i j l / (6*2048^3) *
      (∑ x ∈ F, w x * continuationFee (L x) (A x)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [mul_left_comm _ (w x)]
  exact mul_le_mul_of_nonneg_left (priceRoles P (L x) (A x) h
    (p x hx 0) (p x hx 1) (p x hx 2)) (m x hx)
#print axioms priceRoles
#print axioms sumPrices
end

open Contacts Batch Finset
structure Choices (s : Shape) (f : FrameOf) (k : Fin 3) (t lag : ℕ) (e : Weights) where
  P : Prefix s f k t
  past : keeps P
  count : ℕ
  w : Fin count → ℚ
  nn : ∀ a, 0 ≤ w a
  L : Fin count → Fin 3 → Plan t
  A : Fin count → (Fin 3 → Option Trace) → Prop
  windows : ∀ a (u : Fin 3), suitable P lag e.1 e.2.1 e.2.2 u.val (L a u).stop

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
def Choices.actual (c : Choices s f k t lag e) :=
  ∑ a, c.w a * normalized c.P (c.L a) (c.A a) e.1 e.2.1 e.2.2

def Choices.remaining (c : Choices s f k t lag e) :=
  prior c.P * ∑ a, c.w a * continuationFee (c.L a) (c.A a)

theorem Choices.term (c : Choices s f k t lag e) {v : ℚ} (h : c.remaining ≤ v) :
    c.actual ≤ v * charge s lag e.1 e.2.1 e.2.2 / (6*2048^3) := by
  have u := sumPrices c.P univ c.w c.L c.A c.past (fun i _ => c.nn i)
    (fun i _ j => c.windows i j)
  refine u.trans ?_
  calc
    _ = c.remaining * charge s lag e.1 e.2.1 e.2.2 / (6*2048^3) := by unfold remaining;ring
    _ ≤ _ := by gcongr

def collect (r : ℕ) (a : Shape → ℚ) :=
  a .full + if r=0 then a .left + a .right else 0

def contract (lag r : ℕ) (v : Weights → ℚ) :=
  (∑ e ∈ Joint.terms.toFinset, v e * numerator lag r e.1 e.2.1 e.2.2) / (6*2048^3)

theorem completeRows (r : ℕ) (v : Weights → ℚ)
    (c : ∀ s e, Choices s f k t lag e)
    (h : ∀ s e, e ∈ Joint.terms.toFinset → (s=.full ∨ r=0) → (c s e).remaining ≤ v e) :
    (∑ e ∈ Joint.terms.toFinset, collect r (fun s => (c s e).actual)) ≤ contract lag r v := by
  unfold contract
  rw [sum_div]
  apply sum_le_sum
  intro e m
  have a := (c .full e).term (h .full e m (.inl rfl))
  unfold collect numerator
  by_cases z : r=0
  · simp only [if_pos z,Nat.cast_add,mul_add,add_div]
    exact add_le_add a (add_le_add ((c .left e).term (h _ e m (.inr z)))
      ((c .right e).term (h _ e m (.inr z))))
  simpa only [if_neg z,add_zero] using a
#print axioms completeRows
#print axioms checked
#print axioms repriced
end

section
open Contacts Batch Finset _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
def shifted (P : Grid) (x : Grant) (f d : ℕ) (z : Weights) :=
  term P x (f+z.1+z.2.1) (d+z.2.2) z.1 z.2.1 z.2.2

def priceAt (P : Grid) (x : Grant) (lag r f d : ℕ) :=
  Return.contract lag r (shifted P x f d)

theorem byStops {f : FrameOf} {k : Fin 3} {t lag : ℕ} (r a d : ℕ) (P : Grid) (x : Grant)
    (c : ∀ s e, Choices s f k t lag e)
    (h : ∀ s e, e ∈ Joint.terms.toFinset → (s=.full ∨ r=0) →
      (c s e).remaining ≤ shifted P x a d e) :
    (∑ e ∈ Joint.terms.toFinset, collect r (fun s => (c s e).actual)) ≤ priceAt P x lag r a d :=
  completeRows r (shifted P x a d) c h

theorem priceMono {P G : Grid} (x : Grant) (valid : x.ok) (lag r f d : ℕ)
    (le : ∀ h y i j, i+j ≤ 4 → P h y i j ≤ G h y i j) :
    priceAt P x lag r f d ≤ priceAt G x lag r f d := by
  unfold priceAt Return.contract
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro z m
  have u := (by decide : ∀ a ∈ Joint.terms, a.1+a.2.1 ≤ 3) z (List.mem_toFinset.mp m)
  obtain ⟨a,b,c,e⟩ := valid
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold shifted term
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) a)
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) b))
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) c))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) e)
      (by positivity))

theorem rescale (a : ℚ) (P : Grid) (x : Grant) (lag r f d : ℕ) :
    priceAt (Joint.scale a P) x lag r f d = a * priceAt P x lag r f d := by
  unfold priceAt Return.contract
  rw [←mul_div_assoc,mul_sum]
  apply congrArg (· / _)
  apply sum_congr rfl
  intro z _
  unfold shifted term Joint.scale
  ring
theorem degreeBound (s : Joint.Stream) (ok : ∀ h d, Joint.fits (s h d) h)
    (x : Grant) (u : x.ok) (lag r f d : ℕ) :
    priceAt (Joint.packed s) x lag r f d ≤ priceAt (degreeThree (Joint.packed s)) x lag r f d := by
  apply priceMono x u lag r f d
  intro h y i j _
  unfold degreeThree
  split
  · exact le_rfl
  cases i with
  | zero =>
    cases j with
    | zero => exact le_rfl
    | succ b => simpa [Joint.packed] using (gridStep (ok h y) 0 b).2
  | succ a =>
    cases j with
    | zero => simpa [Joint.packed] using (gridStep (ok h y) a 0).1
    | succ b => exact Joint.compress (ok h y) a b

#print axioms byStops
#print axioms priceMono
#print axioms degreeBound
end

open Finset _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
def score (u : Joint.Query) (p : ℕ → ℚ) (P : Grid) :=
  ∑ f ∈ range (u.total+1), p (f+u.extra) *
    ∑ d ∈ range (u.total-f+1),
      ((u.total-f).descFactorial d : ℚ) / 2048^d * priceAt P u.grant u.lag u.floorAge f d



theorem priceNN {P : Grid} (ok : Joint.valid P) {x : Grant} (hx : x.ok) (lag r f d : ℕ) :
    0 ≤ priceAt P x lag r f d := by
  have a := priceMono (P:=fun _ _ _ _ => 0) x hx lag r f d (fun h y i j _ => ok h y i j)
  simpa [priceAt,Return.contract,shifted,term] using a

theorem scoreMono (u : Joint.Query) (hu : u.grant.ok) {p q : ℕ → ℚ} {P G : Grid}
    (pp : ∀ f, 0≤p f) (va : Joint.valid P) (pq : ∀ f, p f ≤ q f)
    (pg : ∀ h y i j, i+j≤4 → P h y i j ≤ G h y i j) :
    score u p P ≤ score u q G := by
  unfold score
  apply sum_le_sum
  intro f _
  apply mul_le_mul (pq _)
  · apply sum_le_sum
    intro d _
    exact mul_le_mul_of_nonneg_left (priceMono u.grant hu _ _ _ _ pg) (by positivity)
  · exact sum_nonneg (fun d _ => mul_nonneg (by positivity) (priceNN va hu _ _ _ _))
  exact (pp _).trans (pq _)

theorem scaledScore (u : Joint.Query) (p : ℕ → ℚ) (P : Grid) (a b : ℚ) :
    score u (fun i => a*p i) (Joint.scale b P) = (a*b)*score u p P := by
  unfold score
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [rescale]
  ring

theorem roundedScore (u : Joint.Query) (hu : u.grant.ok) {p q : ℕ → ℚ} {P G : Grid}
    (pp : ∀ f, 0≤p f) (va : Joint.valid P)
    (pq : ∀ f, p f ≤ factor13*q f)
    (pg : ∀ h y i j, i+j≤4 → P h y i j ≤ factor13^2*G h y i j)
    {v : ℚ} (nv : 0≤v) (bound : score u q G ≤ Joint.transfer*v) :
    score u p P ≤ (1025:ℚ)/1024 * v := by
  apply scaleRoom _ bound nv
  have a := scoreMono u hu (P:=P) (G:=Joint.scale (factor13^2) G) pp va pq pg
  rw [scaledScore,←pow_succ'] at a
  exact a
#print axioms roundedScore
end

open Contacts Batch Finset _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
variable {f : FrameOf} {k : Fin 3} {t : ℕ}
abbrev Programs (f : FrameOf) (k : Fin 3) (t : ℕ) (u : Joint.Query) :=
    ∀ a d : ℕ, ∀ s e, Choices s f k t u.lag e

def incoming (u : Joint.Query) (p : ℕ → ℚ) (C : Programs f k t u) :=
  ∑ a ∈ range (u.total+1), p (a+u.extra) *
    ∑ d ∈ range (u.total-a+1),
      ((u.total-a).descFactorial d : ℚ) / 2048^d *
        ∑ e ∈ Joint.terms.toFinset, collect u.floorAge (fun s => (C a d s e).actual)

def controlled (u : Joint.Query) (C : Programs f k t u) (P : Grid) :=
  ∀ a d, a+d≤u.total → ∀ s e, e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
    (C a d s e).remaining ≤ shifted P u.grant a d e

theorem calculation (u : Joint.Query) (p : ℕ → ℚ) (C : Programs f k t u) (P : Grid)
    (pp : ∀ a, 0≤p a) (h : controlled u C P) : incoming u p C ≤ score u p P := by
  unfold incoming score
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (pp _)
  apply sum_le_sum
  intro d hd
  rw [mem_range] at ha hd
  exact mul_le_mul_of_nonneg_left (byStops u.floorAge a d P u.grant (C a d)
    (h a d (by omega))) (by positivity)

theorem finalCalculation (u : Joint.Query) (C : Programs f k t u) (hu : u.grant.ok)
    {p q : ℕ → ℚ} {P G : Grid} (pp : ∀ a, 0≤p a) (h : controlled u C P)
    (va : Joint.valid P) (pq : ∀ a, p a ≤ factor13*q a)
    (pg : ∀ a y i j, i+j≤4 → P a y i j ≤ factor13^2*G a y i j)
    {v : ℚ} (nv : 0≤v) (bound : score u q G ≤ Joint.transfer*v) :
    incoming u p C ≤ (1025:ℚ)/1024 * v :=
  (calculation u p C P pp h).trans (roundedScore u hu pp va pq pg nv bound)
#print axioms finalCalculation
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
