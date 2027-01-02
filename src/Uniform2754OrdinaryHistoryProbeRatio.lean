import Uniform2754OrdinaryHistoryProbeRoll
import Uniform2754OrdinaryHistoryProbeSwitch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
section
section
namespace Panel
abbrev Slots := Finset (Fin 4)
def frequency {n : ℕ} (f : Fin n → Slots) (s : Slots) := (univ.filter fun h => f h=s).card
theorem group {n : ℕ} (f : Fin n → Slots) (g : Slots → ℚ) :
    (∏ h,g (f h)) = ∏ s,g s ^ frequency f s := by
  rw [←prod_fiberwise_of_maps_to (f:=fun h => g (f h))
    (show ∀ h ∈ univ,f h ∈ (univ : Finset Slots) from fun _ _ => mem_univ _)]
  apply prod_congr rfl
  intro s _
  rw [frequency,←prod_const]
  apply prod_congr rfl
  intro h e
  rw [(mem_filter.mp e).2]

variable {n : ℕ} (k : Fin 3) (a : Roster n) (i : Fin 11)
def slotsAt (h : Fin n) : Slots := univ.filter fun d => eligible k a (slotTime i d) h
def chance (r : Fin (radix i.val)) (s S : Slots) :=
  avg fun z : Fin (radix i.val) => silentAt
    (fun d => d ∈ s ∧ digitAt _ r (slotTime i d) ≤ digitAt _ z (slotTime i d)) S
def grouped (bad x : Mask) (counts : Slots → ℕ) :=
  avg fun r : Fin (radix i.val) => ∑ S ∈ univ.powerset,(signAt bad S * silentAt x S) *
    ∏ s,chance i r s S ^ counts s

theorem groupedRate (j : ℕ) :
    byMasks k j a i = grouped i (fun d => slotTime i d=j)
      (fun d => inherited k j a (slotTime i d)) (frequency (slotsAt k a i)) := by
  unfold byMasks grouped
  apply congrArg avg
  funext r
  rw [maskSeries,signedMask]
  apply sum_congr rfl
  intro S _
  rw [←group (slotsAt k a i) (fun s => chance i r s S)]
  simp only [chance,slotsAt,mem_filter,mem_univ,true_and]
  rfl

end Panel
end

namespace Debt
abbrev Pending := Site → Prop
variable {H : Type} (p : Tapes H)
def openSites (t : ℕ) (a : Pending) : Pending :=
  fun y => (∃ x,a x ∧ ∃ b,step x b=y) ∧ ¬∃ h,Pair (p.pos h t) y

def paid (t : ℕ) (a : Pending) :=
  ∀ x,a x → Contacts.Joined p (46-t) t x

theorem payNext {t : ℕ} (ht : t<46) (a : Pending) :
    paid p t a ↔ paid p (t+1) (openSites p t a) := by
  rw [paid,show 46-t=46-(t+1)+1 by omega]
  constructor
  · intro h y hy
    obtain ⟨⟨x,hx,b,rfl⟩,miss⟩ := hy
    have q := h x hx
    rw [Contacts.Joined] at q
    exact (q b).resolve_right (fun z => miss (suppliedChild p (Or.inr z)))
  intro h x hx
  rw [Contacts.Joined]
  intro b
  by_cases e : ∃ i,Pair (p.pos i t) (step x b)
  · obtain ⟨i,hi⟩ := e
    exact joinedPair p _ hi
  exact Or.inl (h _ ⟨⟨x,hx,b,rfl⟩,e⟩)

variable (w : Path) (j t : ℕ) (good : Prop)
def canAdvance :=
  if t<j then good ∨ Immediate p w t else
  if t=j then ¬(good ∨ Immediate p w t) else True
def issue (a : Pending) : Pending :=
  fun y => openSites p t a y ∨ j ≤ t ∧ ¬good ∧ y=Sibling w t
def backed :=
  (if t=j then ¬(good ∨ Immediate p w t) else
    good ∨ if t ≤ j then Immediate p w t else Contacts.Joined p (45-t) (t+1) (Sibling w t)) ∧
  (t=j → Contacts.Joined p (45-t) (t+1) (Sibling w t))

theorem paidStep (ht : t<46) (a : Pending) :
    paid p t a ∧ backed p w j t good ↔
    canAdvance p w j t good ∧ paid p (t+1) (issue p w j t good a) := by
  have h : paid p (t+1) (issue p w j t good a) ↔
      paid p (t+1) (openSites p t a) ∧
      (j ≤ t → ¬good → Contacts.Joined p (45-t) (t+1) (Sibling w t)) := by
    rw [show 45-t=46-(t+1) by omega]
    constructor
    · exact fun f => ⟨fun x z => f x (.inl z),fun l z => f _ (.inr ⟨l,z,rfl⟩)⟩
    rintro ⟨u,v⟩ y (e|⟨e,m,rfl⟩)
    · exact u y e
    exact v e m
  rw [h,payNext p ht,backed,canAdvance]
  rcases lt_trichotomy t j with e|e|e
  · simp only [e,e.ne,e.le,not_le.mpr e,if_true,if_false];tauto
  · subst t;simp;tauto
  simp only [e.ne',not_le.mpr e,e.le,not_lt.mpr e.le,if_true,if_false];tauto

end Debt
end

namespace Debt
variable {H : Type} (p : Tapes H) (w : Path) (j : ℕ)
def tick (t : ℕ) (good : Prop) (f : Pending → ℚ) (a : Pending) : ℚ :=
  Masks.ind (canAdvance p w j t good) * f (issue p w j t good a)
def through (t : ℕ) (L : List Prop) (f : Pending → ℚ) : Pending → ℚ :=
  match L with
  | [] => f
  | h::s => tick p w j t h (through (t+1) s f)

theorem stepRate (t : ℕ) (ht : t<46) (a : Pending) (good : Prop) (c : ℚ) :
    tick p w j t good (fun z => Masks.ind (paid p (t+1) z) * c) a =
    Masks.ind (paid p t a) * (Masks.ind (backed p w j t good) * c) := by
  have h := paidStep p w j t good ht a
  have r (x y : Prop) : Masks.ind x * Masks.ind y = Masks.ind (x ∧ y) := by
    by_cases u : x <;> by_cases v : y <;> simp [Masks.ind,u,v]
  rw [tick,←mul_assoc,r,←h,←r,mul_assoc]

theorem stepFun (t : ℕ) (ht : t<46) (good : Prop) (c : ℚ) :
    tick p w j t good (fun z => Masks.ind (paid p (t+1) z) * c) =
    (fun a => Masks.ind (paid p t a) * (Masks.ind (backed p w j t good) * c)) :=
  funext fun a => stepRate p w j t ht a good c

variable {n : ℕ} (k : Fin 3) (x : Roster n) (i : Fin 11) (m : Panel.Mask)
def directAt (d : Fin 4) :=
  Visited (Event.tapes k x.1) (slotTime i d+1) (Sibling (Event.path k x.2) (slotTime i d)) ∨ m d

def advance := through (Event.tapes k x.1) (Event.path k x.2) j (4*i.val)
  [directAt k x i m 0,directAt k x i m 1,directAt k x i m 2,directAt k x i m 3]

def validWord := ∀ d,backed (Event.tapes k x.1) (Event.path k x.2) j (slotTime i d) (directAt k x i m d)

theorem advancePrice (a : Pending) (c : ℚ) :
    advance j k x i m (fun z => Masks.ind (paid (Event.tapes k x.1) (4*i.val+4) z) * c) a =
    Masks.ind (paid (Event.tapes k x.1) (4*i.val) a) * (Masks.ind (validWord j k x i m) * c) := by
  have r (u v : Prop) : Masks.ind (u ∧ v) = Masks.ind u * Masks.ind v := by
    by_cases h : u <;> by_cases l : v <;> simp [Masks.ind,h,l]
  have e (g : Fin 4 → Prop) : (∀ d,g d) ↔ g 0 ∧ g 1 ∧ g 2 ∧ g 3 := by
    constructor
    · exact fun h => ⟨h _,h _,h _,h _⟩
    rintro ⟨b,l,o,t⟩ d
    fin_cases d <;> assumption
  rw [validWord,e,r,r,r]
  simp only [advance,through]
  rw [show 4*i.val+4=4*i.val+1+1+1+1 by omega]
  simp only [stepFun _ _ _ _ (by omega : 4*i.val+1+1+1<46),stepFun _ _ _ _ (by omega : 4*i.val+1+1<46),
    stepFun _ _ _ _ (by omega : 4*i.val+1<46),stepFun _ _ _ _ (by omega : 4*i.val<46),mul_assoc]
  rfl

end Debt
end

namespace Debt
variable {n : ℕ} (j : ℕ) (k : Fin 3) (x : Routes n) (i : Fin 11)
def owed := ∀ d,slotTime i d=j → firstSuccess k j x

theorem validity (p : Panel n i) :
    validWord j k (skeleton x) i (fun d => localWin k (skeleton x) i d p) ↔
    owed j k x i ∧ blockPass k j (skeleton x) i p := by
  rw [validWord,owed,blockPass,←forall_and]
  apply forall_congr'
  intro d
  simp only [backed,firstSuccess,atSlot,inherited,directAt]
  by_cases h : slotTime i d=j
  · simp only [h,if_true,le_refl]
    tauto
  simp only [h,if_false]
  tauto

theorem allOwed (hj : j<44) :
    (∀ b,owed j k x b) ↔ firstSuccess k j x := by
  constructor
  · intro h
    exact h ⟨j/4,by omega⟩ ⟨j%4,by omega⟩ (by simp only [slotTime];omega)
  exact fun h _ _ _ => h

def transfer (f : Pending → ℚ) (a : Pending) :=
  avg fun p => advance j k (skeleton x) i (fun d => localWin k (skeleton x) i d p) f a

def charge :=
  Masks.ind (owed j k x i) * rankFactor k j (skeleton x) i

def rest (t : ℕ) (c : ℚ) (a : Pending) :=
  Masks.ind (paid (Event.tapes k (skeleton x).1) t a) * c

theorem transferRate (c : ℚ) :
    transfer j k x i (rest k x (4*i.val+4) c) =
    rest k x (4*i.val) (charge j k x i * c) := by
  funext a
  have r (u v : Prop) : Masks.ind (u ∧ v) = Masks.ind u * Masks.ind v := by
    by_cases h : u <;> by_cases l : v <;> simp [Masks.ind,h,l]
  unfold transfer rest charge rankFactor
  simp_rw [advancePrice,validity,r,mul_comm _ c]
  rw [avgTimes,avgTimes,avgTimes]

theorem totalCharge (hj : j < 44) :
    (∏ b,charge j k x b) = routeInside k j x := by
  simp only [charge,prod_mul_distrib,←Masks.allProduct (fun b => owed j k x b),allOwed j k x hj]
  rfl

end Debt
end

namespace Debt
abbrev Table := Panel.Slots
def represent (s : Table) : Panel.Mask := fun d => d ∈ s
def maskOf (m : Panel.Mask) : Table := univ.filter m
theorem byTable (m : Panel.Mask) (f : Panel.Mask → ℚ) :
    f m = ∑ s : Table,Masks.ind (Panel.finished (fun d => d ∉ s) m) * f (represent s) := by
  have e (s : Table) : Panel.finished (fun d => d ∉ s) m ↔ s=maskOf m := by
    simp only [Panel.finished,maskOf,Finset.ext_iff,mem_filter,mem_univ,true_and,not_not]
    exact forall_congr' fun _ => iff_comm
  have h : represent (maskOf m) = m := by
    funext d
    simp [represent,maskOf]
  simp [e,Masks.ind,h]

variable {n : ℕ} (k : Fin 3) (a : Roster n) (i : Fin 11)
def mass (s : Table) :=
  Panel.grouped i (fun d => d ∉ s) (fun _ => False)
    (Panel.frequency (Panel.slotsAt k a i))

theorem massExact (s : Table) :
    avg (fun p => Masks.ind (Panel.finished (fun d => d ∉ s)
      (fun d => localWin k a i d p))) = mass k a i s := by
  have e (r) :
      Panel.iterate (fun d => d ∉ s) n (winMask k a i r) (fun _ => False) =
      (∑ S ∈ univ.powerset,(Panel.signAt (fun d => d ∉ s) S * Panel.silentAt (fun _ => False) S) *
        ∏ z,Panel.chance i r z S ^ Panel.frequency (Panel.slotsAt k a i) z) := by
    rw [Panel.maskSeries,Panel.signedMask]
    apply sum_congr rfl
    intro S _
    rw [←Panel.group (Panel.slotsAt k a i) (fun z => Panel.chance i r z S)]
    simp only [Panel.chance,Panel.slotsAt,mem_filter,mem_univ,true_and]
    rfl
  rw [mass,Panel.grouped,avgProd,Paired.swapAvg]
  simp_rw [←e,Panel.foldMasks,false_or]
  rfl

def byTablePrice (f : Panel.Mask → ℚ) :=
  ∑ s : Table,mass k a i s * f (represent s)

theorem exactTable (f : Panel.Mask → ℚ) :
    avg (fun p => f (fun d => localWin k a i d p)) = byTablePrice k a i f := by
  unfold byTablePrice
  simp_rw [←massExact,byTable (fun d => localWin k a i d _) f]
  unfold avg
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro s _
  rw [←sum_mul,div_mul_eq_mul_div]

end Debt
end

namespace Debt
variable {n : ℕ} (j : ℕ) (k : Fin 3) (x : Routes n)
def sweep : ℕ → Pending → ℚ
  | 0 => rest k x 44 (lastRoll k x)
  | d+1 => fun a =>
    let i : Fin 11 := ⟨10-d,by omega⟩
    byTablePrice k (skeleton x) i (fun m => advance j k (skeleton x) i m (sweep d) a)
def remain (d : ℕ) := univ.filter fun i : Fin 11 => 11-d ≤ i.val

theorem sweepRate (d : ℕ) (h : d ≤ 11) :
    sweep j k x d = rest k x (4*(11-d)) ((∏ b ∈ remain d,charge j k x b) * lastRoll k x) := by
  induction d with
  | zero =>
    have e : remain 0=∅ := by ext i;simp [remain]
    rw [sweep,e,prod_empty,one_mul]
  | succ d ih =>
    let i : Fin 11 := ⟨10-d,by omega⟩
    have e : remain (d+1)=insert i (remain d) := by
      ext z
      simp only [remain,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,i]
      omega
    have g : i ∉ remain d := by simp [remain,i];omega
    have w : sweep j k x (d+1) = transfer j k x i (sweep j k x d) := by
      funext a
      rw [sweep,transfer]
      exact (exactTable k (skeleton x) i (fun m => advance j k (skeleton x) i m (sweep j k x d) a)).symm
    rw [w,ih (by omega),show 4*(11-d)=4*i.val+4 by dsimp [i];omega,transferRate,
      e,prod_insert g,mul_assoc,show 4*(11-(d+1))=4*i.val by dsimp [i];omega]

theorem sweepTotal (hj : j<44) (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun y : Routes n => sweep j k y 11 (fun _ => False)) := by
  rw [onlyRoutes k j hj]
  apply congrArg (fun z => Load.unitCap k * z)
  apply congrArg avg
  funext y
  have e : remain 11=univ := by ext i;simp [remain]
  rw [sweepRate _ _ _ _ (by decide),e,totalCharge _ _ _ hj,routeFee,guardPrice,rest]
  simp [Masks.ind,paid]

end Debt
end

namespace Observe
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

end Observe
end

namespace Observe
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

end Observe
end

namespace Observe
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

end Observe
end

namespace Observe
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

end Observe
end

namespace Observe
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

namespace Compare
structure Machine (A B S : Type) where
  next : S → A → S
  cost : S → A → ℚ
  endPrice : S → B → ℚ
  cost_pos : ∀ s a,0 ≤ cost s a
  end_pos : ∀ s b,0 ≤ endPrice s b

variable {A B S T : Type}
variable (M : Machine A B S) (L : Machine A B T)

def Machine.price : S → List A → B → ℚ
  | s,[],b => M.endPrice s b
  | s,a::w,b => M.cost s a * Machine.price (M.next s a) w b

theorem Machine.positive (s : S) (w : List A) (b : B) : 0 ≤ M.price s w b := by
  induction w generalizing s with
  | nil => exact M.end_pos s b
  | cons a w ih => exact mul_nonneg (M.cost_pos _ _) (ih _)

structure Ratio where
  live : ℕ → S → T → Prop
  bound : ℕ → S → T → ℚ
  pos : ∀ n s t,live n s t → 0 ≤ bound n s t
  finish : ∀ s t,live 0 s t → ∀ b,M.endPrice s b ≤ bound 0 s t * L.endPrice t b
  move : ∀ n s t,live (n+1) s t → ∀ a,0 < M.cost s a →
    live n (M.next s a) (L.next t a) ∧
    M.cost s a * bound n (M.next s a) (L.next t a) ≤ bound (n+1) s t * L.cost t a

variable {M L}
theorem Ratio.sound (R : Ratio M L) (w : List A) (b : B) (s : S) (t : T)
    (live : R.live w.length s t) :
    M.price s w b ≤ R.bound w.length s t * L.price t w b := by
  induction w generalizing s t with
  | nil => exact R.finish s t live b
  | cons a w ih =>
    by_cases h : 0 < M.cost s a
    · obtain ⟨e,f⟩ := R.move w.length s t live a h
      rw [Machine.price,Machine.price,List.length_cons]
      refine le_trans (mul_le_mul_of_nonneg_left (ih _ _ e) h.le) ?_
      rw [←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right f (L.positive _ _ _)
    have e := (M.cost_pos s a).antisymm (not_lt.mp h)
    rw [Machine.price,←e,zero_mul]
    exact mul_nonneg (R.pos _ _ _ live) (L.positive _ _ _)

end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
