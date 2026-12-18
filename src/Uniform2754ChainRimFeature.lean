import Uniform2754ChainRimDominates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial




variable {U : Type}

def feature (q : ℕ) (W : ℕ → ℕ → ℕ) (idx : ℕ → ℕ → ℕ) (B : ℕ → ℕ → ℚ) : ℚ[X] :=
  ∑ d ∈ range (q+1),∑ h ∈ range (d+1),C (B d h * W d h) * Polynomial.X^(idx d h)

theorem pullScalar {f : Quote U} (hf : FiniteQuote f) (a : ℚ) (g : U → ℚ) :
    f (fun i => g i*a) = f g * a := by
  obtain ⟨I,L,w,x,e⟩ := hf
  simp only [e,sum_mul,mul_assoc]

theorem boundFeature {f : Quote U} (hf : FiniteQuote f)
    (q : ℕ) (W idx : ℕ → ℕ → ℕ) (F : U → ℕ → ℕ → ℚ) (B : ℕ → ℕ → ℚ)
    (h : ∀ d ≤ q,∀ j ≤ d, |f (fun x => F x d j)| ≤ B d j) :
    Bounds q f (fun x => feature q W idx (F x)) (feature q W idx B) := by
  intro i _
  simp only [feature,finsetSum_coeff,coeff_C_mul_X_pow]
  simp_rw [trackSum hf]
  refine le_trans (abs_sum_le_sum_abs ..) ?_
  apply sum_le_sum
  intro d hd
  refine le_trans (abs_sum_le_sum_abs ..) ?_
  apply sum_le_sum
  intro j hj
  by_cases zz : i = idx d j <;> simp only [zz,↓reduceIte]
  · rw [pullScalar hf,abs_mul,abs_of_nonneg (show 0 ≤ (W d j:ℚ) by positivity)]
    exact mul_le_mul_of_nonneg_right (h d (by simpa using hd) j (by simpa using hj)) (by positivity)
  obtain ⟨I,L,w,x,e⟩ := hf
  simp [e]

def selectRow (n : ℕ) (ok : Prop) (a : ℕ → ℚ) (d j : ℕ) :=
  if n=d ∧ ok then a j else 0

theorem selectFeature (q : ℕ) (W idx : ℕ → ℕ → ℕ)
    (n : ℕ) (ok : Prop) (a : ℕ → ℚ) :
    feature q W idx (selectRow n ok a) =
    if ok ∧ n ≤ q then ∑ j ∈ range (n+1),C (a j * W n j) * Polynomial.X ^ (idx n j)
    else 0 := by
  unfold feature
  by_cases e : ok ∧ n≤q
  · rw [if_pos e,sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le e.2))]
    · simp [selectRow,e.1]
    intro d _ z
    simp [selectRow,Ne.symm z]
  rw [if_neg e]
  apply sum_eq_zero
  intro d hd
  have a : ¬(n=d ∧ ok) := by
    intro h
    exact e ⟨h.2,by simp only [mem_range] at hd; omega⟩
  simp [selectRow,a]

def rawFirst (q : ℕ) (big : Bool) (x : Menu) :=
  selectRow x.2.length (availableCards x.1)
    (Assignment.coeff (x.2.map (padded (if big then bigReserve q else 170))))

def rawLast (q : ℕ) (big : Bool) (s : ℕ) (v : Cards) :=
  selectRow v.length (availableCards v)
    (duplex (finalRates (shell q) (if big then 13 else 0) 0 v) s)

def Region.high (b : Region) := decide (b ≠ .short)

def leftWeight (b : Region) (r d j : ℕ) :=
  if b.left d ∧ r ≤ d then j.choose r else 0

def rightWeight (b : Region) (s r e _j : ℕ) :=
  if b.right e ∧ s+r ≤ e then (e-s).descFactorial r else 0

def leftFeature (b : Region) (q r : ℕ) :=
  feature q (leftWeight b r) (fun d j => (q+1)*d+(j-r))

def rightFeature (b : Region) (q s r : ℕ) :=
  feature q (rightWeight b s r) (fun e j => (q+1)*(e-s-r)+j)

theorem leftExact (b : Region) (q r : ℕ) (x : Menu) :
    earlyPart (shell q) b q r x = leftFeature b q r (rawFirst q b.high x) := by
  unfold leftFeature rawFirst
  rw [selectFeature]
  by_cases p : b.left x.2.length
  · have e : earlyK (shell q).load x.2.length b.padding =
        if b.high then bigReserve q else 170 := by
      change earlyK q _ _ = _
      cases b <;> simp [Region.left,Region.padding,Region.high,earlyK] at p ⊢
      omega
    simp only [earlyPart,p,true_and,leftLane,e,firstTable,leftWeight]
    split_ifs <;> first | tauto | simp_all
  simp [earlyPart,p,leftWeight]

theorem rightExact (b : Region) (q s r : ℕ) (v : Cards) :
    latePart (shell q) b q s r v = rightFeature b q s r (rawLast q b.high s v) := by
  unfold rightFeature rawLast
  rw [selectFeature]
  by_cases p : b.right v.length
  · have e : lateK (shell q).load b.padding v.length =
        lateK (shell q).load (if b.high then 13 else 0) 0 := by
      cases b <;> simp [Region.right,Region.padding,Region.high,lateK] at p ⊢
      omega
    have x : finalRates (shell q) b.padding v.length v =
        finalRates (shell q) (if b.high then 13 else 0) 0 v := by
      cases v <;> simp only [finalRates,e]
    simp only [latePart,p,true_and,rightLane,x,secondTable,rightWeight]
    split_ifs <;> first | tauto | simp_all
  simp [latePart,p,rightWeight]
def isolated (v : Mask) := ∃ i : Fin 4, 2 ≤ i.val ∧ v = {i}
def lateClass (v : Mask) (n : ℕ) := if isolated v then min 11 n else 0

theorem lateSame (q n : ℕ) (v : Mask) (d : Fin 4) :
    lateQuote q q n v (program q d) = lateQuote q q (lateClass v n) v (program q 0) := by
  change lateQuote q q n v (program q 0) = _
  by_cases p : isolated v
  · rw [lateClass,if_pos p]
    by_cases h : 10 < n
    · rw [min_eq_left (by omega),reduceLimit _ _ _ _ _ h]
    rw [min_eq_right (by omega)]
  rw [lateClass,if_neg p]
  funext f
  unfold lateQuote
  refine congrArg (fun G : Quote Cards => G (fun l => f l.reverse)) ?_
  unfold fine
  dsimp only
  by_cases z : v=∅
  · simp [z,Wide.History2754.firstLoss]
  split
  · rename_i i _
    split
    · rename_i h
      exfalso
      obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr z
      have e := h.2 j hj
      apply p
      refine ⟨i,h.1,?_⟩
      ext a
      rw [mem_singleton]
      exact ⟨fun ha => h.2 a ha,fun eq => (e.trans eq.symm) ▸ hj⟩
    rfl
  rfl

structure Raw where
  F : ℕ → Fin 4 → ℕ → Mask → Bool → ℕ → ℕ → ℚ
  G : ℕ → ℕ → Mask → Bool → ℕ → ℕ → ℕ → ℚ

def Raw.expand (B : Raw) : Library where
  P := fun q d n m b r => leftFeature b q r (B.F q d n m b.high)
  T := fun q _ n m b s r => rightFeature b q s r (B.G q (lateClass m n) m b.high s)

structure Raw.Ready (B : Raw) : Prop where
  front : ∀ q,3 ≤ q → q ≤ 28 → ∀ d,∀ count ≤ q,∀ m ∈ Bands.first d,∀ big,∀ l ≤ q,∀ j ≤ l,
    |earlyInput q d count m (fun x => rawFirst q big x l j)| ≤ B.F q d count m big l j
  rear : ∀ q,3 ≤ q → q ≤ 28 → ∀ v,∀ n ≤ min 11 q,(¬isolated v → n=0) →
      ∀ big,∀ s ≤ q,∀ e ≤ q,∀ j ≤ e,
    |lateQuote q q n v (program q 0) (fun x => rawLast q big s x e j)| ≤ B.G q n v big s e j

theorem Raw.ready {B : Raw} (h : B.Ready) : B.expand.Ready := by
  constructor
  · intro q lo hi d count hq m hm b r _
    have x : earlyPart (shell q) b q r = fun x => leftFeature b q r (rawFirst q b.high x) :=
      funext (leftExact b q r)
    rw [x]
    exact boundFeature (earlyFinite ..) _ _ _ _ _ (h.front q lo hi d count hq m hm b.high)
  intro q lo hi d n hn v b s hs r _
  have x : latePart (shell q) b q s r = fun x => rightFeature b q s r (rawLast q b.high s x) :=
    funext (rightExact b q s r)
  rw [x,lateSame q n v d]
  exact boundFeature (lateFinite ..) _ _ _ _ _ (h.rear q lo hi v (lateClass v n)
    (by unfold lateClass; split <;> omega) (by intro z; simp [lateClass,z]) b.high s hs)
abbrev DuoRow := ℕ → ℕ → ℚ
abbrev DuoCost := Cost × Cost
abbrev Cube := ℕ → DuoRow

def addTerm (a : DuoCost) (p : DuoRow) (s j : ℕ) :=
  advance a.1 (p s) j + if s=0 then 0 else advance a.2 (p (s-1)) j

theorem addSwap (a b : DuoCost) (p : DuoRow) :
    addTerm a (addTerm b p) = addTerm b (addTerm a p) := by
  funext s j
  rcases s with _|(_|s) <;> rcases j with _|(_|j) <;>
    simp [addTerm,advance] <;> ring

theorem consEq (a : DuoCost) (p : PairList) :
    duplex (a::p) = addTerm a (duplex p) := by
  funext s j
  simp [duplex,addTerm]

theorem snocEq (a : DuoCost) (p : PairList) :
    duplex (p ++ [a]) = addTerm a (duplex p) := by
  induction p with
  | nil => exact consEq _ _
  | cons b p ih =>
    rw [List.cons_append,consEq,ih,addSwap,consEq]

def addTicket (r : ℕ → DuoCost) (x : Cube) : Cube
  | 0 => fun _ _ => 0
  | n+1 => addTerm (r n) (x n)

def singletonRow (k : ℕ) (ok : Prop) (p : DuoRow) : Cube :=
  fun n => if k=n ∧ ok then p else fun _ _ => 0

theorem addZero (r : DuoCost) : addTerm r (fun _ _ => 0) = fun _ _ => 0 := by
  funext s j
  simp [addTerm,advance]

theorem addSingleton (k : ℕ) (ok : Prop) (p : DuoRow) (r : ℕ → DuoCost) :
    addTicket r (singletonRow k ok p) = singletonRow (k+1) ok (addTerm (r k) p) := by
  funext n
  cases n with
  | zero => simp [addTicket,singletonRow]
  | succ n =>
    by_cases e : k=n
    · subst n
      by_cases z : ok
      · simp [addTicket,singletonRow,z]
      simp [addTicket,singletonRow,z,addZero]
    simp [addTicket,singletonRow,e,addZero]

def rateTicket (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) (n : ℕ) :=
  endPair 2 (if n=0 then 12 else if big then bigReserve q else 104) C

def back (q : ℕ) (big : Bool) (v : Cards) : Cube :=
  singletonRow v.length (availableCards v)
    (duplex (finalRates (shell q) (if big then 13 else 0) 0 v.reverse))

theorem backCons (q : ℕ) (big : Bool) (v : Cards) (C : Finset Wide.Ticket) :
    back q big (C::v) =
      if C.Nonempty then addTicket (rateTicket q big C) (back q big v) else fun _ _ _ => 0 := by
  have av : availableCards (C::v) ↔ C.Nonempty ∧ availableCards v := by simp [availableCards]
  unfold back
  by_cases h : C.Nonempty
  case neg => funext n; simp [av,h,singletonRow]
  have e : finalRates (shell q) (if big then 13 else 0) 0 (C::v).reverse =
      finalRates (shell q) (if big then 13 else 0) 0 v.reverse ++ [rateTicket q big C v.length] := by
    rw [List.reverse_cons,←show v.reverse.length=v.length from List.length_reverse]
    cases v.reverse with
    | nil => rfl
    | cons x l => cases big <;> simp [finalRates,rateTicket,lateK,shell]
  rw [if_pos h,e,snocEq,addSingleton,List.length_cons]
  simp [av,h]

theorem backEq (q : ℕ) (big : Bool) (v : Cards) (n s j : ℕ) :
    back q big v n s j =
    selectRow v.reverse.length (availableCards v.reverse)
      (duplex (finalRates (shell q) (if big then 13 else 0) 0 v.reverse) s) n j := by
  have e : availableCards v.reverse ↔ availableCards v := by simp [availableCards]
  by_cases z : v.length = n ∧ availableCards v <;>
    simp only [back,singletonRow,selectRow,List.length_reverse,e,z,true_and,↓reduceIte]

