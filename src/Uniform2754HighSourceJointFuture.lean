import Uniform2754HighSourceJointRole
import Uniform2754HighSourceJointTable
import Uniform2754HighSourceJointLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
section
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
structure Prefix (s : Shape) (f : FrameOf) (k : Fin 3) (t : ℕ) where
  A : Ticket → Prop
  B : Ticket → Prop
  C : Ticket → Prop
  atA : ∀ x, A x → f.atSite s.a ((Event.path k x).site (t+s.a)) 1024
  atB : ∀ x, B x → f.atSite 1 ((Event.path k x).site (t+1)) 1025
  atC : ∀ x, C x → f.atSite (s.b+1) ((Event.path k x).site (t+(s.b+1))) (2*(1024+size s.b))

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
def Prefix.weights (d : ℕ) (r : Site) : Weights :=
  (unitRate k t d r s.a P.A,unitRate k t d r 1 P.B,unitRate k t d r (s.b+1) P.C)

structure Role (d : ℕ) (r : Site) : Prop where
  lo : 2≤d
  hi : t+d≤44
  aim : d≤9 → aimed (orient f.reverse f.site.val r.val d) d
  freeA : stableUntil k (t+s.a) (t+d) P.A
  freeB : stableUntil k (t+1) (t+d) P.B
  freeC : stableUntil k (t+(s.b+1)) (t+d) P.C

def limits (d : ℕ) (r : Site) (x : Weights) :=
    probability (pin k t d r P.A) ≤ probability P.A * (x.1 / (2048:ℚ)) ∧
    probability (pin k t d r P.B) ≤ probability P.B * (x.2.1 / (2048:ℚ)) ∧
    probability (pin k t d r P.C) ≤ probability P.C * (x.2.2 / (2048:ℚ))

theorem single {d : ℕ} {r : Site} (q : Role P d r) :
    limits P d r (P.weights d r) ∧
    allowed s d (orient f.reverse f.site.val r.val d) (P.weights d r) := by
  simp only [limits,Prefix.weights]
  refine ⟨⟨mass k t d r q.hi P.A q.freeA,mass k t d r q.hi P.B q.freeB,
    mass k t d r q.hi P.C q.freeC⟩,?_⟩
  have l := q.lo
  have a : s.a≤1 := by cases s <;> decide
  have b : s.b≤1 := by cases s <;> decide
  have hA := rateSupport k t d r f (j:=s.a) (z:=1024) P.A (a.trans (Nat.le_trans (by decide : 1≤2) l)) P.atA
  have hB := rateSupport k t d r f (j:=1) (z:=1025) P.B (Nat.le_trans (by decide : 1≤2) l) P.atB
  have hC := rateSupport k t d r f (j:=s.b+1) (z:=2*(1024+size s.b)) P.C
    ((Nat.succ_le_succ b).trans l) P.atC
  rw [show d-(s.b+1)=d-s.b-1 by omega] at hC
  have out := qualify s d (orient f.reverse f.site.val r.val d) (unitRate k t d r s.a P.A,unitRate k t d r 1 P.B,unitRate k t d r (s.b+1) P.C) l q.aim
  simp only at out
  exact out hA hB hC
#print axioms single
end

section
open Contacts Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable (s : Shape) (f : FrameOf) (k : Fin 3) (t : ℕ)
def marker (j : ℕ) (z : ℤ) (x : Ticket) :=
  f.atSite j ((Event.path k x).site (t+j)) z

theorem fix {j d : ℕ} (lo : j≤d) (hi : t+d≤44) (z : ℤ) :
    stableUntil k (t+j) (t+d) (marker f k t j z) := by
  intro x b e
  unfold marker at *
  rw [←drawSite k _ _ (by omega),Window.rewriteBits,Equiv.apply_symm_apply]
  rw [Window.patchStart _ _ _ _ _ (by omega),drawSite k _ _ (by omega)]
  exact e

def starts : Prefix s f k t :=
  ⟨marker f k t s.a 1024,marker f k t 1 1025,marker f k t (s.b+1) (2*(1024+size s.b)),
   fun _ e => e,fun _ e => e,fun _ e => e⟩

theorem spent (x : Ticket) (m : marker f k t s.b (1024+size s.b) x)
    (b : (Event.path k x).dir (t+s.b)=f.turnBit false) :
    (starts s f k t).C x := by
  change f.atSite (s.b+1) ((Event.path k x).site (t+(s.b+1))) (2*(1024+size s.b))
  rw [←Nat.add_assoc,Path.follows,b]
  simpa only [Bool.toNat_false,Nat.cast_zero,add_zero] using f.stepSite m false

theorem startRole {d : ℕ} {r : Site} (lo : 2≤d) (hi : t+d≤44)
    (a : d≤9 → aimed (orient f.reverse f.site.val r.val d) d) :
    Role (starts s f k t) d r := by
  have l : s.a≤1 := by cases s <;> decide
  have u : s.b≤1 := by cases s <;> decide
  exact ⟨lo,hi,a,fix f k t (j:=s.a) (by omega) hi 1024,
    fix f k t (j:=1) (by omega) hi 1025,
    fix f k t (j:=s.b+1) (by omega) hi (2*(1024+size s.b))⟩
#print axioms spent
#print axioms startRole
end

section
open Contacts Batch
section
open _root_.Alias29.Digest (Ticket)
abbrev Masses := ℚ × ℚ × ℚ
def total (x y z : Masses) :=
  x.1 * (y.2.1 * z.2.2 + y.2.2 * z.2.1) +
  x.2.1 * (y.1 * z.2.2 + y.2.2 * z.1) +
  x.2.2 * (y.1 * z.2.1 + y.2.1 * z.1)

def bill (m : Masses) (x : Weights) : Masses :=
  (m.1*(x.1/2048),m.2.1*(x.2.1/2048),m.2.2*(x.2.2/2048))

theorem total_le {x y z a b c : Masses} (h : 0 ≤ x) (i : 0 ≤ y) (j : 0 ≤ z)
    (u : x ≤ a) (v : y ≤ b) (w : z ≤ c) : total x y z ≤ total a b c := by
  simp only [Prod.le_def,Prod.fst_zero,Prod.snd_zero] at h i j u v w
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨i₁,i₂,i₃⟩ := i
  obtain ⟨j₁,j₂,j₃⟩ := j
  obtain ⟨u₁,u₂,u₃⟩ := u
  obtain ⟨v₁,v₂,v₃⟩ := v
  obtain ⟨w₁,w₂,w₃⟩ := w
  unfold total
  gcongr <;> first | positivity | nlinarith

theorem exactBill (m : Masses) (x y z : Weights) :
    total (bill m x) (bill m y) (bill m z) =
    (m.1*m.2.1*m.2.2) * perm x y z / 2048^3 := by
  simp only [bill,perm,total,Nat.cast_add,Nat.cast_mul]
  ring

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)

def Prefix.fees : Masses := (probability P.A,probability P.B,probability P.C)
abbrev Stop := Option (ℕ × Site)
def rates : Stop → Weights
  | none => (1,1,1)
  | some (d,r) => P.weights d r

def costs : Stop → Masses
  | none => bill P.fees (1,1,1)
  | some (d,r) => (probability (pin k t d r P.A),probability (pin k t d r P.B),
      probability (pin k t d r P.C))

def suitable (lag i j l u : ℕ) : Stop → Prop
  | none => i+j+l≤u
  | some (d,r) => u < i+j+l ∧ (if u < i then lag+4 else if u < i+j then lag+8 else lag+12) ≤ d ∧
      Role P d r

theorem singleBound {lag i j l u : ℕ} {a : Stop} (e : suitable P lag i j l u a) :
    0 ≤ costs P a ∧ costs P a ≤ bill P.fees (rates P a) ∧ adm s lag i j l u (rates P a) := by
  cases a with
  | none =>
    simp only [suitable] at e
    refine ⟨?_,le_rfl,?_⟩
    · simp only [costs,bill,Prefix.fees,Prod.le_def,Prod.fst_zero,Prod.snd_zero]
      exact ⟨mul_nonneg (probNN _) (by norm_num),mul_nonneg (probNN _) (by norm_num),
        mul_nonneg (probNN _) (by norm_num)⟩
    rw [adm,if_neg (not_lt.mpr e)]
    rfl
  | some m =>
    obtain ⟨d,r⟩ := m
    obtain ⟨a,b,q⟩ := e
    obtain ⟨w,h⟩ := single P q
    simp only [costs,rates,bill,Prefix.fees,Prod.le_def,Prod.fst_zero,Prod.snd_zero]
    refine ⟨⟨probNN _,probNN _,probNN _⟩,w,?_⟩
    rw [adm,if_pos a]
    exact ⟨_,_,b,h⟩
#print axioms singleBound
end

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)

def prior := P.fees.1*P.fees.2.1*P.fees.2.2

theorem positive : 0 ≤ prior P := by
  exact mul_nonneg (mul_nonneg (probNN _) (probNN _)) (probNN _)

theorem fixedRoles {lag i j l : ℕ} {x y z : Stop}
    (a : suitable P lag i j l 0 x) (b : suitable P lag i j l 1 y)
    (c : suitable P lag i j l 2 z) :
    (scale i j l : ℚ) * total (costs P x) (costs P y) (costs P z) / 6 ≤
    prior P * charge s lag i j l / (6 * 2048^3) := by
  obtain ⟨hx,ux,ex⟩ := singleBound P a
  obtain ⟨hy,uy,ey⟩ := singleBound P b
  obtain ⟨hz,uz,ez⟩ := singleBound P c
  have t := total_le hx hy hz ux uy uz
  rw [exactBill] at t
  have u : (scale i j l:ℚ) * perm (rates P x) (rates P y) (rates P z) ≤ charge s lag i j l := by
    exact_mod_cast bound ex ey ez
  calc
    _ ≤ (scale i j l:ℚ) * (prior P * perm (rates P x) (rates P y) (rates P z) / 2048^3) / 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t (by positivity)) (by norm_num)
    _ = prior P * ((scale i j l:ℚ) * perm (rates P x) (rates P y) (rates P z)) / (6*2048^3) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u (positive P)) (by norm_num)
#print axioms fixedRoles
#print axioms checked
#print axioms repriced
end

section
section
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
def relative (f : FrameOf) (d : ℕ) (r : Site) :=
  orient f.reverse f.site.val r.val d

theorem atParent {f : FrameOf} {d : ℕ} {r a : Site} {c : Bool}
    (g : cone (size d) (relative f d a)) (e : Pair r (step a c)) :
    aimed (relative f d r) d := by
  by_cases eq : r=a
  · subst r;exact .inl g
  obtain ⟨y,l,u,h⟩ := g
  have m : f.atSite d a y := h.symm
  have b : f.turnBit (f.turnBit c)=c := by unfold FrameOf.turnBit;cases f.reverse <;> simp
  obtain ⟨z,q⟩ : ∃ z, step r z=step a c := by
    rcases e with e|e
    · exact ⟨false,e.symm⟩
    exact ⟨true,e.symm⟩
  have w := f.otherSite m (f.turnBit c) z eq (by rw [b];exact q)
  have k := bitNat (f.turnBit c)
  unfold bit at k
  exact .inr ⟨y+(f.turnBit c).toNat,by omega,by omega,w.symm⟩

theorem along {f : FrameOf} {j : ℕ} {a : Site} (g : cone (size j) (relative f j a)) (c : Bool) :
    cone (size (j+1)) (relative f (j+1) (step a c)) := by
  obtain ⟨y,l,u,h⟩ := g
  have m : f.atSite j a y := h.symm
  have b : f.turnBit (f.turnBit c)=c := by unfold FrameOf.turnBit;cases f.reverse <;> simp
  have w := f.stepSite m (f.turnBit c)
  rw [b] at w
  have k := bitNat (f.turnBit c)
  unfold bit at k
  rw [size_succ]
  exact ⟨2*y+(f.turnBit c).toNat,by omega,by omega,w.symm⟩

theorem aimedRole (s : Shape) (k : Fin 3) (x : Ticket) (i d : ℕ) {r : Site} {c : Bool}
    (lo : 2≤d) (hi : i+1+d≤44)
    (e : Pair r (step ((Event.path k x).site (i+1+d)) c)) :
    Role (starts s (firstFrame k x i) k (i+1)) d r := by
  apply startRole s _ k _ lo hi
  intro _
  obtain ⟨z,l,u,m⟩ := Deck.targetBand k x i d
  exact atParent ⟨z,l,u,m.symm⟩ e
#print axioms aimedRole
#print axioms fixedRoles
end

open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
structure Release where
  time : Fin 46
  pos : 0 < time.val

def Release.prev (r : Release) : Fin 46 := ⟨r.time.val-1,by omega⟩
def Release.cut (r : Release) := r.time.val/4

variable (r : Release)
def graft (x y : Ticket) := deal.symm (Deck.append r.prev r.cut (deal x) (deal y))

theorem invol (x y : Ticket) : graft r (graft r x y) (graft r y x)=x := by
  simp only [graft,Equiv.apply_symm_apply,Deck.back,Equiv.symm_apply_apply]

theorem before (x y : Ticket) : known r.time r.cut (graft r x y) x := by
  unfold known graft
  rw [Equiv.apply_symm_apply]
  refine ⟨rfl,?_,fun j h => by simp [Deck.append,not_le_of_gt h]⟩
  intro j h
  have e : ¬ r.prev < j := by
    have u := r.pos
    simp only [Release.prev,Fin.lt_def] at *
    omega
  simp [Deck.append,e]

theorem beyond (x y : Ticket) : holds r.prev r.cut (graft r x y) y := by
  unfold holds graft
  rw [Equiv.apply_symm_apply]
  exact ⟨fun j h => by simp [Deck.append,h],fun j h => by simp [Deck.append,h],rfl⟩

variable {n : ℕ} (R : Fin n → Release)
def renew (x y : Bucket n) : Bucket n := fun f => graft (R f) (x f) (y f)
def reassign : Equiv.Perm (Bucket n × Bucket n) :=
  Function.Involutive.toPerm (fun z => (renew R z.1 z.2,renew R z.2 z.1))
    (by
      rintro ⟨x,y⟩
      exact Prod.ext (funext fun i => invol (R i) (x i) (y i))
        (funext fun i => invol (R i) (y i) (x i)))

theorem pairProb {A B : Type} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    probability (fun z : A × B => P z.1 ∧ Q z.2) = probability P * probability Q := by
  have h (a : A) (b : B) : Masks.ind (P a ∧ Q b) = Masks.ind (P a) * Masks.ind (Q b) := by
    unfold Masks.ind;split_ifs <;> simp_all
  unfold probability avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [h,←mul_sum,←sum_mul]
  ring

theorem refresh (P Q : Bucket n → Prop)
    (past : ∀ a b, (∀ i, known (R i).time (R i).cut (a i) (b i)) → (P a ↔ P b))
    (future : ∀ a b, (∀ i, holds (R i).prev (R i).cut (a i) (b i)) → (Q a ↔ Q b)) :
    probability (fun x => P x ∧ Q x) = probability P * probability Q := by
  have w : probability (fun _ : Bucket n => True) = 1 := by simp [probability,Masks.ind,avgConst]
  rw [←pairProb,←mul_one (probability (fun x => P x ∧ Q x)),←w,←pairProb]
  unfold probability avg
  rw [←Equiv.sum_comp (reassign R)]
  apply congrArg (· / _)
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  change Masks.ind ((P (renew R x y) ∧ Q (renew R x y)) ∧ True) = Masks.ind (P x ∧ Q y)
  rw [and_true,past (renew R x y) x (fun i => before (R i) (x i) (y i)),future (renew R x y) y (fun i => beyond (R i) (x i) (y i))]
#print axioms refresh
end

section
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} (R : Fin n → Release)
def preserved (H : Fin n → Ticket → Prop) :=
  ∀ i a b, known (R i).time (R i).cut a b → (H i a ↔ H i b)

theorem holdSymm {r : Release} {a b : Ticket} (e : holds r.prev r.cut a b) :
    holds r.prev r.cut b a :=
  ⟨fun j h => (e.1 j h).symm,fun j h => (e.2.1 j h).symm,e.2.2.symm⟩

theorem separate (H : Fin n → Ticket → Prop) (Q T : Bucket n → Prop)
    (past : preserved R H)
    (lift : ∀ a y, history H a → (∀ i, holds (R i).prev (R i).cut (y i) (a i)) → (Q a ↔ T y)) :
    probability (fun x => history H x ∧ Q x) =
      (∏ i, probability (H i)) * probability T := by
  rw [←historyProb,←pairProb]
  have w : probability (fun _ : Bucket n => True) = 1 := by simp [probability,Masks.ind,avgConst]
  rw [←mul_one (probability (fun x => history H x ∧ Q x)),←w,←pairProb]
  unfold probability avg
  rw [←Equiv.sum_comp (reassign R)]
  apply congrArg (· / _)
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  change Masks.ind ((history H (renew R x y) ∧ Q (renew R x y)) ∧ True) = Masks.ind (history H x ∧ T y)
  rw [and_true]
  apply congrArg Masks.ind
  apply propext
  have e : history H (renew R x y) ↔ history H x :=
    forall_congr' (fun i => past i _ _ (before (R i) (x i) (y i)))
  rw [e]
  apply and_congr_right
  intro h
  exact lift _ _ (e.mpr h) (fun i => holdSymm (r:=R i) (beyond (R i) (x i) (y i)))

theorem separatePins (k : Fin 3) (r : Fin n → Site)
    (H : Fin n → Ticket → Prop) (Q T : Bucket n → Prop)
    (past : preserved R H)
    (lift : ∀ a y, history H a → (∀ i, (Event.path k (a i)).site (R i).time.val=r i) →
      (∀ i, holds (R i).prev (R i).cut (y i) (a i)) → (Q a ↔ T y)) :
    probability (fun x => history (fun i a => H i a ∧ (Event.path k a).site (R i).time.val=r i) x ∧ Q x) =
      (∏ i, probability (fun a => H i a ∧ (Event.path k a).site (R i).time.val=r i)) * probability T := by
  apply separate R _ Q T
  · intro i a b e
    simp only [past i a b e,knownSite k e _ le_rfl]
  · intro a y h u
    exact lift a y (fun i => (h i).1) (fun i => (h i).2) u
#print axioms separatePins
end

open Contacts Batch Deck Paths Finset
open _root_.Alias29.Digest (Ticket)
structure Trace where
  site : Fin 47 → Site
  dir : Fin 46 → Bool
  rank : Fin 44 → ℕ
  last : GuardWord

variable (r : Release)
def readFrom (z : Site) (x : Ticket) : Trace :=
  ⟨fun j => walk z x r.time.val (j.val-r.time.val),
    fun j => if r.time≤j then Event.turn x j.val else false,
    fun j => if r.time.val≤j.val then Event.digits x j.val else 0,Event.last x⟩

def observe (k : Fin 3) (a : Ticket) : Trace :=
  ⟨fun j => (Event.path k a).site (max j.val r.time.val),
    fun j => if r.time≤j then Event.turn a j.val else false,
    fun j => if r.time.val≤j.val then Event.digits a j.val else 0,Event.last a⟩

theorem sameTrace (k : Fin 3) {z : Site} {x a : Ticket}
    (p : (Event.path k a).site r.time.val=z) (e : holds r.prev r.cut x a) :
    observe r k a=readFrom r z x := by
  have u := r.pos
  have q : r.prev.val+1=r.time.val := by unfold Release.prev;simp;omega
  unfold observe readFrom
  congr 1
  · funext j
    have v := followTail (k:=k) e (j.val-r.time.val) (by omega)
    rw [q,p,show r.time.val+(j.val-r.time.val)=max j.val r.time.val by omega] at v
    exact v
  · funext j
    split
    next b =>
      have h : r.prev<j := by change r.prev.val<j.val;change r.time.val≤j.val at b;omega
      exact (e.1 j h).symm
    rfl
  · funext j
    split
    next b => exact (copyDigit r.prev r.cut e j.val (by unfold Release.cut;omega)).symm
    rfl
  · have h : (splitRanks x.2).2=(splitRanks a.2).2 := e.2.2
    unfold Event.last
    rw [h]

theorem continuation {n : ℕ} (R : Fin n → Release) (k : Fin 3) (z : Fin n → Site)
    (H : Fin n → Ticket → Prop) (past : preserved R H) (T : (Fin n → Trace) → Prop) :
    probability (fun x => history (fun i a => H i a ∧ (Event.path k a).site (R i).time.val=z i) x ∧
        T (fun i => observe (R i) k (x i))) =
    (∏ i, probability (fun a => H i a ∧ (Event.path k a).site (R i).time.val=z i)) *
      probability (fun y : Bucket n => T (fun i => readFrom (R i) (z i) (y i))) := by
  apply separatePins R k z H _ _ past
  intro a y _ h e
  exact iff_of_eq (congrArg T (funext fun i => sameTrace (R i) k (h i) (e i)))
#print axioms continuation
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
