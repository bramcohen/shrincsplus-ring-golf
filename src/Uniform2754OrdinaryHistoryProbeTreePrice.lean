import Uniform2754OrdinaryHistoryProbeSweep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Observe
section
section
def owner : Atom → ℕ
  | .pair t _ | .turn t => t/4
  | _ => 11

variable (k : Fin 3) (r a : Ticket) (q : Atom)
theorem uniqueBlock (i : Fin 11) (e : owner q ≠ i.val) : passesBlock k r {q} a i := by
  intro d
  dsimp only
  unfold safeTurn skipPairs
  have f (x : Site) : Atom.pair (4*i.val+d.val) x ≠ q := by
    rintro rfl
    simp only [owner] at e
    omega
  have g : Atom.turn (4*i.val+d.val) ≠ q := by
    rintro rfl
    simp only [owner] at e
    omega
  simp [f,g]

theorem uniqueEnd (e : owner q < 11) : endSafe k r {q} (Event.terminal k a) := by
  have f (x : Site) : Atom.pair 44 x ≠ q := by
    rintro rfl
    simp only [owner] at e
    omega
  have g (x : Site) : Atom.pair 45 x ≠ q := by
    rintro rfl
    simp only [owner] at e
    omega
  have h (i) : Atom.last i ≠ q := by
    rintro rfl
    simp only [owner] at e
    omega
  simp [endSafe,skipPairs,f,g,h]

def hit : Factors where
  block i x v z := if owner q=i.val then Masks.ind (¬slotSafe k r {q} i x v z) else 1
  last x y := if owner q<11 then 1 else Masks.ind (¬endSafe k r {q} (PhysicalRanks.realize x y))

theorem hitAmount (j : ℕ) (hq : allowedAtom q) :
    (hit k r q).amount k a = Masks.ind (fires k j r a q) := by
  have e := smoothIff k r {q} j a (by simpa)
  simp only [mem_singleton,forall_eq] at e
  have b : fires k j r a q ↔ ¬((∀ i,passesBlock k r {q} a i) ∧ endSafe k r {q} (Event.terminal k a)) := by
    rw [e,not_not]
  rw [b]
  unfold Factors.amount Factors.factorsAt hit
  dsimp only
  rw [sameEnd]
  by_cases h : owner q < 11
  · let i : Fin 11 := ⟨owner q,h⟩
    have g : (∀ z,passesBlock k r {q} a z) ↔ passesBlock k r {q} a i := by
      refine ⟨fun p => p _,fun p z => ?_⟩
      by_cases l : owner q=z.val
      · rwa [show z=i from Fin.ext l.symm]
      exact uniqueBlock k r a q z l
    rw [if_pos h,mul_one,g,and_iff_left (uniqueEnd k r a q h),prod_eq_single i]
    · rw [if_pos (show owner q=i.val from rfl)]
      rfl
    · intro z _ hz
      exact if_neg (fun l => hz (Fin.ext l.symm))
    simp
  have g (i : Fin 11) : owner q ≠ i.val := by omega
  have l : ∀ i,passesBlock k r {q} a i := fun i => uniqueBlock k r a q i (g i)
  simp only [if_neg h,if_neg (g _),prod_const_one,one_mul,and_iff_right l]
end

abbrev TestBit := {q : Atom // allowedAtom q}
inductive Tree (n : ℕ) where
  | accept
  | reject
  | ask (i : Fin n) (q : TestBit) (yes no : Tree n)

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket)
abbrev Laws (n : ℕ) := Fin n → Factors

def fee (F : Laws n) (x : Bucket n) := ∏ h,(F h).amount k (x h)
def changeLaw (F : Laws n) (i : Fin n) (B : Factors) : Laws n :=
  fun h => if h=i then (F h).times B else F h

theorem feeChange (F : Laws n) (x : Bucket n) (i : Fin n) (B : Factors) :
    fee k (changeLaw F i B) x = fee k F x * B.amount k (x i) := by
  have g (h : Fin n) : ((changeLaw F i B) h).amount k (x h) =
      (F h).amount k (x h) * (if h=i then B.amount k (x i) else 1) := by
    by_cases e : h=i <;> simp [changeLaw,e,Factors.timesEq]
  unfold fee
  simp_rw [g]
  rw [prod_mul_distrib]
  simp

def lawPrice (F : Laws n) :=
  ∏ h,avg (fun x => (F h).tableStep 11 (startVertex k x))

theorem feeMean (F : Laws n) :
    lawPrice k F = avg (fee k F) := by
  unfold lawPrice
  simp_rw [←Factors.dpPrice,←Factors.factorMean]
  unfold avg fee
  rw [prod_div_distrib,Fintype.prod_sum (fun h z => (F h).amount k z)]
  simp only [Bucket,Fintype.card_fun,prod_const,Nat.cast_pow,card_univ]

def outcome (x : Bucket n) : Tree n → ℚ
  | .accept => 1
  | .reject => 0
  | .ask i q y z => if fires k j r (x i) q.val then outcome x y else outcome x z

def price : Tree n → Laws n → ℚ
  | .accept,F => lawPrice k F
  | .reject,_ => 0
  | .ask i q y z,F => price y (changeLaw F i (hit k r q.val)) +
      price z (changeLaw F i (smooth k r {q.val} 0))

theorem treePrice (t : Tree n) (F : Laws n) :
    price k r t F = avg (fun x => fee k F x * outcome k j r x t) := by
  induction t generalizing F with
  | accept => simp [price,outcome,feeMean]
  | reject => simp [price,outcome,avgConst]
  | ask i q y z ih il =>
    rw [price,ih,il]
    unfold avg
    rw [←add_div,←sum_add_distrib]
    apply congrArg (fun a : ℚ => a / _)
    apply sum_congr rfl
    intro x _
    simp only [outcome]
    rw [feeChange,feeChange,hitAmount _ _ _ _ j q.property,
      silence _ _ _ j _ (by simpa using q.property)]
    by_cases e : fires k j r (x i) q.val <;> simp [Masks.ind,e]
end

section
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
end

section
variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket)
theorem readFound (x : Bucket n) :
    reads k j r (found k j r x) = collect k j r x := by
  funext p
  apply propext
  simp only [reads,found,collect,probeHit]
  constructor
  · rintro ⟨z,h,i,u⟩
    exact ⟨i,z,h,u⟩
  rintro ⟨i,z,h,u⟩
  exact ⟨z,h,i,u⟩

theorem canFront (m t : ℕ) (s : Site) (e : t+m=46) :
    Can k j r (fun x : Bucket n => frontGate (found k j r x) m t s) := by
  induction m generalizing t s with
  | zero => simpa only [frontGate] using (alwaysCan (n:=n) (k:=k) (j:=j) (r:=r) False)
  | succ m ih =>
    simp only [frontGate]
    apply canAll
    intro b
    exact (canFind (.pair t (step s b)) (show t ≤ 45 by omega)).either (ih _ _ (by omega))

theorem canEarly (t : ℕ) (ht : t<44) :
    Can k j r (fun x : Bucket n => ∀ b,earlyGate k r (found k j r x) t b) := by
  apply canAll
  intro b
  exact (canFind (.turn t) ht).either
    (canFind (.pair (t+1) (step (Sibling (Event.path k r) t) b)) (show t+1 ≤ 45 by omega))

theorem canLate (t : ℕ) (ht : t<44) :
    Can k j r (fun x : Bucket n => lateGate k r (found k j r x) t) :=
  (canFind (.turn t) ht).either (canFront k j r _ _ _ (by omega))

theorem canDeep (hj : j<44) :
    Can k j r (fun x : Bucket n => deepAt j k n x r) := by
  have past := canAll _ (fun t : Fin j => canEarly (n:=n) k j r t.val (by omega))
  have later := canAll _ (fun t : Fin 44 =>
    (alwaysCan (j ≤ t.val)).neg.either (canLate (n:=n) k j r t.val t.isLt))
  have endTest := canAll _ (fun i : Fin 4 =>
    canFind (k:=k) (j:=j) (r:=r) (n:=n) (.last i) trivial)
  apply ((canEarly k j r j hj).neg.both (past.both (later.both endTest))).translate
  intro x
  rw [←admittedDeep,←readFound,readsIff,allGates]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨hj,a,fun t e => b ⟨t,e⟩,fun t l h => (c ⟨t,h⟩).resolve_left (not_not.mpr l),d⟩
  rintro ⟨_,a,b,c,d⟩
  exact ⟨a,fun t => b t t.isLt,fun t => or_iff_not_imp_left.mpr (fun h =>
    c t (not_not.mp h) t.isLt),d⟩
end

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket)
def blank : Laws n := fun _ => ⟨fun _ _ _ _ => 1,fun _ _ => 1⟩
theorem blankFee (x : Bucket n) : fee k blank x = 1 := by
  simp [fee,blank,Factors.amount,Factors.factorsAt]

def Recognizes (t : Tree n) :=
  ∀ x,outcome k j r x t = Masks.ind (deepAt j k n x r)

theorem available (hj : j<44) : ∃ t : Tree n,Recognizes k j r t := by
  obtain ⟨t,e⟩ := canDeep (n:=n) k j r hj .accept .reject
  exact ⟨t,fun x => by rw [e,outcome,outcome];rfl⟩

theorem priceTotal (f : Ticket → Tree n) (h : ∀ a,Recognizes k j a (f a)) :
    occurrenceCost (deepAt j) k n =
      Load.unitCap k * avg (fun a => price k a (f a) blank) := by
  rw [occurrenceCost,avgTimes,Paired.swapAvg]
  apply congrArg (fun z => Load.unitCap k * z)
  apply congrArg avg
  funext a
  rw [treePrice k j]
  simp only [blankFee,one_mul]
  exact congrArg avg (funext (fun x => (h a x).symm))
end Observe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
