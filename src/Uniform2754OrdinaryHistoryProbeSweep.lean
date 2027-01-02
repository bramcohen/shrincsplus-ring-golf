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

#print axioms groupedRate
end Panel
end

namespace Debt
section
section
section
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
end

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
end

section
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
end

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
end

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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
