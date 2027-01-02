import Uniform2754HighSourceOrbitFlip
import Uniform2754HighSourceOwnership
import Uniform2754HighSourceThreeRate
import Uniform2754HighSourceOrbitRealization
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

section
open Finset Contacts Batch
set_option maxHeartbeats 2400000
section
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
section
open scoped Classical
set_option maxRecDepth 16000
section
set_option maxHeartbeats 2200000
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag n : ℕ} {e : Weights}
    (c : Choices s f k t lag e)

def normalize : Choices s f k t lag e :=
  {c with w := fun j => c.w j / prior c.P, nn := fun j => div_nonneg (c.nn j) (positive c.P)}

def futureSum := ∑ a,c.w a * continuationFee (c.L a) (c.A a)

theorem normalizeBound : (normalize c).remaining ≤ futureSum c := by
  change prior c.P * (∑ a,(c.w a / prior c.P) * continuationFee (c.L a) (c.A a)) ≤ _
  unfold futureSum
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rcases (positive c.P).eq_or_lt with z|z
  · rw [←z,zero_mul]
    exact mul_nonneg (c.nn a) (probNN _)
  rw [←mul_assoc,mul_div_cancel₀ _ z.ne']

theorem probWitness {X : Type} [Fintype X] (p : X → Prop) (x : X) (h : p x) :
    0 < probability p := by
  letI : Nonempty X := ⟨x⟩
  unfold probability avg
  apply div_pos _ (by positivity)
  apply sum_pos' _ ⟨x,mem_univ _,by simp [Masks.ind,h]⟩
  intro y _
  unfold Masks.ind
  split <;> norm_num

theorem priorLive (a : Fin c.count) (g : Fin 6) (x : Bucket 3)
    (h : booked c.P (c.L a) (c.A a) g x) : 0 < prior c.P := by
  have p (j : Fin 3) : prep c.P (realSeat j) (x j) := by
    have u := h.1 ((shuffle g).symm j)
    rw [show order g ((shuffle g).symm j)=j from (shuffle g).apply_symm_apply j] at u
    cases q : (c.L a ((shuffle g).symm j)).stop with
    | none => rw [q] at u;exact u
    | some z =>
      obtain ⟨d,r⟩ := z
      rw [q] at u
      exact u.1
  exact mul_pos (mul_pos (probWitness c.P.A (x 0) (p 0)) (probWitness c.P.B (x 1) (p 1)))
    (probWitness c.P.C (x 2) (p 2))

def maskClaim (x : Bucket 3) (D : Claim c n) : Claim (normalize c) n :=
  fun g a b => if booked c.P (c.L a) (c.A a) g x then D g a b else 0

theorem scaledBudget (x : Bucket 3) (D : Claim c n) (q : ℚ) (low : 0≤q)
    (bound : ∀ g a,booked c.P (c.L a) (c.A a) g x →
      prior c.P * avg (D g a) ≤ q*c.w a) :
    available (normalize c) (maskClaim c x D) q := by
  intro g a
  unfold maskClaim
  by_cases h : booked c.P (c.L a) (c.A a) g x
  · simp only [if_pos h]
    change avg (D g a) ≤ q*(c.w a/prior c.P)
    rw [←mul_div_assoc,le_div_iff₀ (priorLive c a g x h),mul_comm]
    exact bound g a h
  simp only [if_neg h,avgConst]
  exact mul_nonneg low ((normalize c).nn a)
end

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag n : ℕ} {e : Weights}
    (c : Choices s f k t lag e)

theorem keepRequest (x : Bucket 3) (D : Claim c n) (b : Bucket n) :
    request (normalize c) (maskClaim c x D) x b = request c D x b := by
  unfold request
  apply congrArg (· / (copies e:ℚ))
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro a _
  change maskClaim c x D g a b * Masks.ind (booked c.P (c.L a) (c.A a) g x) = _
  unfold maskClaim Masks.ind
  split <;> simp

variable (u : Joint.Query) (p : ℕ → ℚ) (C : Programs f k t u)

def adjusted : Programs f k t u := fun a d s e => normalize (C a d s e)
def restricted (x : Bucket 3) (D : Demands u C n) : Demands u (adjusted u C) n :=
  fun a d s e => maskClaim (C a d s e) x (D a d s e)
theorem invoicesEq (x : Bucket 3) (D : Demands u C n) (s : Shape) :
    invoices u (adjusted u C) (restricted u C x D) x s = invoices u C D x s := by
  funext b
  unfold invoices adjusted restricted
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl
    (fun _ _ => keepRequest _ _ _ _)))

def actualFees (D : Demands u C n) (x : Bucket 3) :=
  ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
    booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
    (n.descFactorial 3:ℚ) * (prior (C a d s e).P * avg (D a d s e g j)) ≤
      p (a+u.extra) * dated u a d * (C a d s e).w j

def perTriple (n : ℕ) (p : ℕ → ℚ) (i : ℕ) := p i / n.descFactorial 3

theorem normalizeFees (hn : 3≤n) (pp : ∀ i,0≤p i) (x : Bucket 3) (D : Demands u C n)
    (h : actualFees u p C D x) :
    charged u (perTriple n p) (adjusted u C) (restricted u C x D) := by
  intro a d m s e he
  apply scaledBudget (C a d s e) x (D a d s e) _
    (mul_nonneg (div_nonneg (pp _) (by positivity)) (datedNN u a d))
  intro g j z
  have l : (0:ℚ)<n.descFactorial 3 := by
    exact_mod_cast Nat.descFactorial_pos.mpr hn
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ l,mul_comm]
  exact h a d m s e he g j z

theorem controlFees (P : Joint.Grid)
    (h : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
      futureSum (C a d s e) ≤ shifted P u.grant a d e) : controlled u (adjusted u C) P :=
  fun a d m s e z b => (normalizeBound (C a d s e)).trans (h a d m s e z b)

theorem scoreDiv (hn : 3≤n) (P : Joint.Grid) :
    (n.descFactorial 3:ℚ)*score u (perTriple n p) P = score u p P := by
  have l : (0:ℚ)<n.descFactorial 3 := by exact_mod_cast Nat.descFactorial_pos.mpr hn
  unfold score perTriple
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [←mul_assoc,mul_div_cancel₀ _ l.ne']
end

variable (k : Fin 3) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)
structure ColumnProof (y : Ticket) where
  u : Joint.Query
  age : u.floorAge ≠ 0 → floor k i ≠ 0
  p : ℕ → ℚ
  nn : ∀ a,0 ≤ p a
  C : Programs (firstFrame k y i) k (i+1) u
  D : Bucket 3 → Demands u C n
  budget : ∀ x,actualFees u p C (D x) x
  cover : ∀ x s b,due s k y i hn hi b x ≤ invoices u C (D x) x s b
  grid : Joint.Grid
  nextStep : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
      futureSum (C a d s e) ≤ shifted grid u.grant a d e

theorem columnPay (y : Ticket) (R : ColumnProof k i hn hi y) :
    avg (folded k i hn hi y) ≤ incoming R.u (perTriple n R.p) (adjusted R.u R.C) := by
  rw [←balance]
  apply avgMono
  intro x
  let D := restricted R.u R.C x (R.D x)
  let q := perTriple n R.p
  let L := adjusted R.u R.C
  have budget : charged R.u q L D := normalizeFees R.u R.p R.C hn R.nn x _ (R.budget x)
  have cover (s b) : due s k y i hn hi b x ≤ invoices R.u L D x s b := by
    unfold L D
    rw [invoicesEq]
    exact R.cover x s b
  by_cases h : R.u.floorAge=0
  · exact receipt R.u q L D budget x h (fun s b => due s k y i hn hi b x) cover
  have eq : disburse R.u q L x = reserve R.u q L x .full := by
    unfold disburse fee collect reserve
    simp only [if_neg h,add_zero]
  change _ ≤ disburse R.u q L x
  rw [eq]
  exact (fullOnly k i hn hi y x (R.age h)).trans
    ((avgMono (cover .full)).trans (invoiceBound R.u q L D budget x .full))

theorem columnScore (y : Ticket) (R : ColumnProof k i hn hi y) :
    (n.descFactorial 3:ℚ)*avg (folded k i hn hi y) ≤ score R.u R.p R.grid := by
  have z := controlFees R.u R.C R.grid R.nextStep
  have w := (columnPay k i hn hi y R).trans
    (calculation _ _ _ _ (fun a => div_nonneg (R.nn a) (by positivity)) z)
  exact (mul_le_mul_of_nonneg_left w (by positivity : (0:ℚ)≤n.descFactorial 3)).trans_eq
    (scoreDiv R.u R.p hn R.grid)

theorem selectedColumns {h : ℕ} (hh : h≤11) (lo : 2≤h)
    (R : ∀ y,ColumnProof k i hn hi y) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => score (R y).u (R y).p (R y).grid) := by
  apply le_trans (physicalThree k i hn hi hh lo)
  exact mul_le_mul_of_nonneg_left (avgMono fun y => columnScore k i hn hi y (R y)) (Load.capPos k)
end

variable (s : Shape) (k : Fin 3) (i : ℕ) (y : Ticket)

theorem initialMass (early : i<8) :
    2*prior (tight s (firstFrame k y i) k (i+1)) ≤ threeRate k i ^ 3 := by
  let P := tight s (firstFrame k y i) k (i+1)
  have A : probability P.A ≤ threeRate k i :=
    tileRate k y i early (s.a,0) (by cases s <;> decide) (by cases s <;> decide)
      (by cases s <;> decide)
  have B : probability P.B ≤ threeRate k i :=
    tileRate k y i early (1,1) (by decide) (by decide) (by decide)
  have C : 2*probability P.C ≤ threeRate k i :=
    (half s k i (by omega) (firstFrame k y i)).le.trans
      (tileRate k y i early (s.b,size s.b) (by cases s <;> decide)
        (by cases s <;> decide) le_rfl)
  have u := (probNN P.A).trans A
  calc
    _ = probability P.A * probability P.B * (2*probability P.C) := by
      change 2*(probability P.A*probability P.B*probability P.C)=_
      ring
    _ ≤ threeRate k i * threeRate k i * threeRate k i :=
      mul_le_mul (mul_le_mul A B (probNN _) u) C (mul_nonneg (by norm_num) (probNN _))
        (mul_nonneg u u)
    _ = _ := by ring

theorem branchFees (early : i<8) {r a b q : ℚ}
    (split : r≤a+b) (lo : 0≤a) (hi : 0≤b)
    (first : threeRate k i ^ 3*a≤q) (second : threeRate k i ^ 3*b≤q) :
    prior (tight s (firstFrame k y i) k (i+1))*r ≤ q := by
  have h := initialMass s k i y early
  let p := prior (tight s (firstFrame k y i) k (i+1))
  have u : 0 ≤ p := positive _
  have v : 2*p*r ≤ threeRate k i ^ 3*(a+b) :=
    (mul_le_mul_of_nonneg_left split (mul_nonneg (by norm_num) u) : 2*p*r ≤ 2*p*(a+b)).trans
      (mul_le_mul_of_nonneg_right h (add_nonneg lo hi))
  change p*r ≤ q
  linarith only [v,first,second]
end

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (u : Joint.Query)
    (p : ℕ → ℚ) (C : Programs (firstFrame k y i) k (i+1) u)
    (A B : Demands u C n)

def combine : Demands u C n :=
  fun a d s e g j b => A a d s e g j b + B a d s e g j b

theorem invoiceAdd (s : Shape) (x : Bucket 3) (b : Bucket n) :
    invoices u C (combine k i y u C A B) x s b =
    invoices u C A x s b + invoices u C B x s b := by
  unfold invoices request combine
  simp only [add_mul,sum_add_distrib,add_div]

def prefixBill (x : Bucket 3) :=
  ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
    booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
    0 ≤ avg (A a d s e g j) ∧
      (n.descFactorial 3:ℚ)*(threeRate k i ^ 3 * avg (A a d s e g j)) ≤
        p (a+u.extra)*dated u a d*(C a d s e).w j

theorem pairBudget (early : i<8)
    (init : ∀ a d s e,(C a d s e).P=tight s (firstFrame k y i) k (i+1))
    (x : Bucket 3) (a0 : prefixBill k i y u p C A x) (b0 : prefixBill k i y u p C B x) :
    actualFees u p C (combine k i y u C A B) x := by
  intro a d m s e he g j z
  obtain ⟨l,h⟩ := a0 a d m s e he g j z
  obtain ⟨r,w⟩ := b0 a d m s e he g j z
  let N := (n.descFactorial 3:ℚ)
  have pos : 0 ≤ N := by unfold N;positivity
  unfold combine
  rw [avgPlus,init,mul_left_comm]
  have left := mul_nonneg pos l
  have right := mul_nonneg pos r
  rw [mul_left_comm] at h w
  exact branchFees s k i y early (mul_add N _ _).le left right h w
end

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)

def branch (s : Shape) (x : Bucket 3) (b : Bucket n) (v : Bool) :=
  let t := clock s i hi
  if Event.turn (x 2) t.val=(firstFrame k y i).turnBit false then
    Masks.ind (raw s k y i hn b (if v then mirror t x else x)) else 0

theorem foldedBoth (s : Shape) (x : Bucket 3) (b : Bucket n) :
    due s k y i hn hi b x =
    branch k i hn hi y s x b false + branch k i hn hi y s x b true := by
  unfold branch due foldWeight
  simp only [Bool.false_eq_true,if_false,if_true]
  split <;> simp

structure Port where
  u : Joint.Query
  age : u.floorAge ≠ 0 → floor k i ≠ 0
  p : ℕ → ℚ
  nn : ∀ a,0 ≤ p a
  C : Programs (firstFrame k y i) k (i+1) u
  init : ∀ a d s e,(C a d s e).P=tight s (firstFrame k y i) k (i+1)
  D : Bucket 3 → Bool → Demands u C n
  budget : ∀ x v,prefixBill k i y u p C (D x v) x
  cover : ∀ x s b v,branch k i hn hi y s x b v ≤ invoices u C (D x v) x s b
  grid : Joint.Grid
  nextStep : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
      futureSum (C a d s e) ≤ shifted grid u.grant a d e

def ported (early : i<8) (R : Port k i hn hi y) : ColumnProof k i hn hi y where
  u := R.u
  age := R.age
  p := R.p
  nn := R.nn
  C := R.C
  D := fun x => combine k i y R.u R.C (R.D x false) (R.D x true)
  budget := fun x => pairBudget k i y R.u R.p R.C _ _ early R.init x
    (R.budget x false) (R.budget x true)
  cover := by
    intro x s b
    rw [foldedBoth,invoiceAdd]
    exact add_le_add (R.cover x s b false) (R.cover x s b true)
  grid := R.grid
  nextStep := R.nextStep

theorem paidThree {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (R : ∀ y,Port k i hn hi y) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => score (R y).u (R y).p (R y).grid) :=
  selectedColumns k i hn hi hh lo (fun z => ported k i hn hi z early (R z))
end

section
set_option maxHeartbeats 2200000
section
set_option maxHeartbeats 2300000
variable (t : Fin 46) (c : ℕ)

def refillTail (x z : Ticket) := deal.symm (Deck.append t c (deal x) (deal z))
theorem returnTail (x z : Ticket) :
    refillTail t c (refillTail t c x z) (refillTail t c z x) = x := by
  simp only [refillTail,Equiv.apply_symm_apply,Deck.back,Equiv.symm_apply_apply]

def swapTail : Equiv.Perm (Ticket × Ticket) :=
  Function.Involutive.toPerm (fun w => (refillTail t c w.1 w.2,refillTail t c w.2 w.1))
    (fun _ => Prod.ext (returnTail t c _ _) (returnTail t c _ _))

def changedLast (x : Bucket 3) (z : Ticket) :=
  Function.update x 2 (refillTail t c (x 2) z)

theorem refreshed (F : Bucket 3 → ℚ) :
    avg (fun x => avg (fun z => F (changedLast t c x z))) = avg F := by
  have e := sameAvg (transport (n:=3) 2 (swapTail t c)) (fun z => F z.1)
  rw [avgProd,avgProd] at e
  simp only [avgConst] at e
  exact e

theorem edge (x z : Ticket) : Event.turn (refillTail t c x z) t.val = Event.turn x t.val := by
  change (deal (refillTail t c x z)).2.1 t = (deal x).2.1 t
  rw [refillTail,Equiv.apply_symm_apply]
  simp [Deck.append]

theorem preservedTail (x z : Ticket) : known t c (refillTail t c x z) x := by
  unfold known refillTail
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,fun j h => if_neg (not_lt.mpr h.le),fun j h => if_neg (not_le.mpr h)⟩

theorem forcedTail (x z : Ticket) : holds t c (refillTail t c x z) z := by
  unfold holds refillTail
  rw [Equiv.apply_symm_apply]
  exact ⟨fun j h => if_pos h,fun j h => if_pos h,rfl⟩
end

variable (t : Fin 46) (c : ℕ) (out : Bool) (x z : Ticket)

def actualTicket (v : Bool) := if v then invert t (refillTail t c x z) else x
def virtualTicket (v : Bool) := if v then refillTail t c x z else invert t (refillTail t c x z)

theorem invertKnown (x : Ticket) : known t c (invert t x) x := by
  unfold known invert
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,fun j h => if_neg (ne_of_lt h),fun _ _ => rfl⟩

theorem invertHolds (x : Ticket) : holds t c (invert t x) x := by
  unfold holds invert
  rw [Equiv.apply_symm_apply]
  exact ⟨fun j h => if_neg (ne_of_gt h),fun _ _ => rfl,rfl⟩

theorem knownTrans {a b d : Ticket} (u : known t c a b) (v : known t c b d) : known t c a d :=
  ⟨u.1.trans v.1,fun j h => (u.2.1 j h).trans (v.2.1 j h),
    fun j h => (u.2.2 j h).trans (v.2.2 j h)⟩

theorem independent (v : Bool) : holds t c (virtualTicket t c x z v) z := by
  have q := forcedTail t c x z
  cases v with
  | true => exact q
  | false =>
    have p := invertHolds t c (refillTail t c x z)
    exact ⟨fun j h => (p.1 j h).trans (q.1 j h),
      fun j h => (p.2.1 j h).trans (q.2.1 j h),p.2.2.trans q.2.2⟩

theorem branchBridge (v : Bool) (e : Event.turn x t.val=out) :
    bridge t c out (actualTicket t c x z v) (virtualTicket t c x z v) x := by
  cases v with
  | false =>
    refine ⟨knownTrans t c (invertKnown t c _) (preservedTail t c x z),?_,?_⟩
    · exact (invertTime t _).trans (congrArg (!·) (edge t c x z))
    · simp only [actualTicket,Bool.false_eq_true,if_false,e,if_true]
      exact ⟨fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  | true =>
    have u := invertKnown t c (refillTail t c x z)
    refine ⟨⟨u.1.symm,fun j h => (u.2.1 j h).symm,fun j h => (u.2.2 j h).symm⟩,?_,?_⟩
    · simp only [actualTicket,virtualTicket,if_true,invertTime,Bool.not_not]
    · have h := invertHolds t c (refillTail t c x z)
      have n : (!out) ≠ out := by cases out <;> decide
      simp only [actualTicket,virtualTicket,if_true,invertTime,edge,e,if_neg n]
      exact ⟨fun j m => (h.1 j m).symm,fun j m => (h.2.1 j m).symm,h.2.2.symm⟩
end

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
    (s : Shape) (cut : ℕ) (x : Bucket 3) (b : Bucket n)

def detached (v : Bool) (z : Ticket) :=
  let t := clock s i hi
  if Event.turn (x 2) t.val=(firstFrame k y i).turnBit false then
    Masks.ind (raw s k y i hn b (Function.update x 2 (actualTicket t cut (x 2) z v)))
  else 0

def transfer (v : Bool) := avg (detached k i hn hi y s cut x b v)

theorem inward (z : Ticket) :
    detached k i hn hi y s cut x b true z =
    branch k i hn hi y s (changedLast (clock s i hi) cut x z) b true := by
  simp only [detached,branch,actualTicket,if_true,changedLast,mirror,
    Function.update_self,Function.update_idem,edge]

theorem outwardEq (z : Ticket) :
    detached k i hn hi y s cut x b false z =
    branch k i hn hi y s x b false := by
  simp only [detached,branch,actualTicket,Bool.false_eq_true,if_false,Function.update_eq_self]

theorem transferEq (v : Bool) :
    avg (fun a => transfer k i hn hi y s cut a b v) =
    avg (fun a => branch k i hn hi y s a b v) := by
  cases v with
  | false =>
    apply congrArg avg
    funext a
    exact (congrArg avg (funext fun z => outwardEq k i hn hi y s cut a b z)).trans (avgConst _)
  | true =>
    refine Eq.trans ?_ (refreshed (clock s i hi) cut (fun a => branch k i hn hi y s a b true))
    exact congrArg avg (funext fun a => congrArg avg (funext fun z => inward k i hn hi y s cut a b z))

def pairCost :=
  transfer k i hn hi y s cut x b false + transfer k i hn hi y s cut x b true

theorem pairAvg :
    avg (fun a => avg (pairCost k i hn hi y s cut a)) = avg (marginal s k y i hn hi) := by
  unfold marginal
  rw [Paired.swapAvg,Paired.swapAvg (fun a b => due s k y i hn hi b a)]
  apply congrArg avg
  funext w
  unfold pairCost
  simp_rw [foldedBoth]
  rw [avgPlus,avgPlus,transferEq,transferEq]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
