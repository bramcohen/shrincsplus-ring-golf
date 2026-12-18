import Uniform2754ChainLateProofCensus
import Uniform2754ChainLateProofZero
import Uniform2754ChainLateProofFreeze
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def profileBill (j : Fin 44) (k : Fin 3) (i : Fin 28) (mass : LateCount.Full.Profile → ℚ) :=
  ∑ c : Fin 9, if ordered j c then 0 else scale k i *
    projectedBill (i.val+1) j.val (span j.val) c
      (LateCount.Full.total (LateCount.Full.grid (i.val+1)) mass k (i.val+1) j.val)

theorem profileLimit (j : Fin 44) (k : Fin 3) (i : Fin 28) (mass : LateCount.Full.Profile → ℚ)
    (upper : ∀ p ∈ LateCount.Full.grid (i.val+1),
      LateCount.Full.census k (Nat.succ_pos i.val) j.isLt p ≤ mass p) :
    projected j k i ≤ profileBill j k i mass := by
  apply sum_le_sum
  intro c _
  by_cases h : ordered j c
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h,part]
  apply mul_le_mul_of_nonneg_left _ (by unfold scale Load.commonPrice Load.common; positivity)
  exact LateCount.Full.measured k (Nat.succ_pos i.val) j.isLt (by omega) (by unfold span;omega)
    (span_le _) (by unfold span;omega) c mass upper

theorem fromProfiles (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val)
    (mass : LateCount.Full.Profile → ℚ)
    (upper : needsProjection j i → ∀ p ∈ LateCount.Full.grid (i.val+1),
      LateCount.Full.census k (Nat.succ_pos i.val) j.isLt p ≤ mass p) :
    cell j k i ≤ direct j k i + (if needsProjection j i then profileBill j k i mass else 0) +
      (if j.val < 34 then incomplete j k i else 0) := by
  rw [reduced j k i hj]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  split
  next h => exact profileLimit j k i mass (upper h)
  next => exact le_rfl
#print axioms fromProfiles
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


theorem splitTurn (P : Ticket → Prop) (r : ℕ) (d : Bool) :
    probability (fun x => P x ∧ Event.turn x r=d) +
    probability (fun x => P x ∧ Event.turn x r=(!d)) = probability P := by
  unfold probability avg
  rw [←add_div,←sum_add_distrib]
  apply congrArg (fun z : ℚ => z / (Fintype.card Ticket:ℚ))
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> cases e : Event.turn x r <;> cases d <;> simp [Masks.ind,h,e]

theorem frozenStep (k : Fin 3) (r : ℕ) (ref : Ticket) (hr : r < 46) :
    probability (frozen k (r+1) ref) = probability (frozen k r ref) * (1/2) := by
  have step : frozen k (r+1) ref =
      fun y => frozen k r ref y ∧ Event.turn y r = Event.turn ref r := by
    funext y
    apply propext
    constructor
    · exact fun e => ⟨⟨fun t ht => e.1 t (by omega),fun t ht => e.2.1 t (by omega),e.2.2⟩,
        e.2.1 r (Nat.lt_succ_self r)⟩
    rintro ⟨⟨pos,dir,dig⟩,turn⟩
    refine ⟨?_,?_,dig⟩
    · intro t ht
      rcases Nat.eq_or_lt_of_le ht with rfl | h
      · rw [Path.follows,Path.follows,pos r le_rfl]
        exact congrArg (Alias29.step _) turn
      exact pos _ (by omega)
    intro t ht
    by_cases e : t=r
    · subst t; exact turn
    exact dir _ (by omega)
  rw [step]
  have cap := bitAfter (frozenExposed k r ref hr.le) hr ((Event.path k ref).site r)
    (fun y e => e.1 r le_rfl)
  have parts := splitTurn (frozen k r ref) r (Event.turn ref r)
  exact le_antisymm (cap _) (by linarith only [parts,cap (!(Event.turn ref r))])

theorem frozenPrice (k : Fin 3) (r : ℕ) (ref : Ticket) (hr : r ≤ 46) :
    probability (frozen k r ref) = probability (frozen k 0 ref) / 2^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [frozenStep k r ref hr,ih (by omega),pow_succ (2:ℚ) r]
    ring
#print axioms frozenPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

theorem rootRate (k : Fin 3) (ref : Ticket) :
    probability (fun y => Event.owner k y = Event.owner k ref) = 1 / Event.width k := by
  unfold probability
  rw [ticketAxes k (fun u _ _ => Masks.ind (u=Event.owner k ref))]
  simp only [avgConst]
  rw [avg]
  rw [sum_eq_single (Event.owner k ref)]
  · simp [Masks.ind]
  · intro i _ ne; simp [Masks.ind,ne]
  · simp

theorem independentParts {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (P : A → Prop) (Q : B → Prop) :
    probability (fun z : A × B => P z.1 ∧ Q z.2) =
    probability (fun z : A × B => P z.1) * probability (fun z : A × B => Q z.2) := by
  have eq (a : A) (b : B) : Masks.ind (P a ∧ Q b) = Masks.ind (Q b) * Masks.ind (P a) := by
    by_cases p : P a <;> by_cases q : Q b <;> simp [Masks.ind,p,q]
  unfold probability
  rw [avgProd,avgProd (fun z : A × B => Masks.ind (P z.1)),avgProd (fun z : A × B => Masks.ind (Q z.2))]
  simp only [eq,avgConst]
  unfold avg
  rw [←sum_div]
  simp only [← sum_mul,← mul_sum]
  ring

theorem initialRate (k : Fin 3) (ref : Ticket) :
    probability (frozen k 0 ref) =
      (1 / Event.width k:ℚ) * probability (fun y => Event.digits y = Event.digits ref) := by
  have eq : frozen k 0 ref = fun y => Event.owner k y = Event.owner k ref ∧
      Event.digits y = Event.digits ref := by
    funext y
    apply propext
    constructor
    · intro h
      refine ⟨?_,h.2.2⟩
      have z := congrArg Fin.val (h.1 0 le_rfl)
      exact Fin.ext (show (Event.owner k y).val = (Event.owner k ref).val from z)
    · rintro ⟨u,d⟩
      refine ⟨?_,fun t h => (by omega),d⟩
      intro t ht
      have : t=0 := by omega
      subst t
      apply Fin.ext
      change (Event.owner k y).val = (Event.owner k ref).val
      rw [u]
  rw [eq,←rootRate k ref]
  exact independentParts (fun r => Event.owner k (r,ref.2) = Event.owner k ref)
    (fun z => Event.digits (ref.1,z) = Event.digits ref)
#print axioms initialRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def atom (k : Fin 3) (t : ℕ) (y : Ticket) :=
  if t = 0 then ((Event.width k-1:ℕ):ℚ) / Event.width k else
    ((1 / Event.width k:ℚ) * probability (fun z => Event.digits z = Event.digits y)) / 2^t

theorem exitMass {b : Bucket n} {a : Schedule n j} {owner i : Fin n}
    (z : Exit k x b a owner i) (hj : j<44) :
    probability z.H = atom k z.stopAt (b i) := by
  cases z with
  | unused off clear =>
    exact offMean k (Event.owner k x)
  | follow same =>
    simp only [Exit.H,Exit.stopAt,frozenPrice k (j+1) (b i) (by omega),initialRate,
      atom,Nat.succ_ne_zero,if_false]
  | gone r d ok _ =>
    have lo := ok.1
    have hi := ok.2.1
    simp only [Exit.H,Exit.stopAt,frozenPrice k r (b i) (by omega),initialRate,
      atom]
    cases r with
    | zero => omega
    | succ r => rfl

theorem generatedPrice (v : Population k n j x) (b : Bucket n) (g : generated v b) :
    probability (history v.H) = ∏ i, atom k (v.r i) (b i) := by
  obtain ⟨h,a,f,s,_,_,rfl⟩ := g
  rw [historyProb]
  exact prod_congr rfl fun i _ => exitMass (s i) h.1

theorem regionFormula (hn : 0<n) (hj : j<44) {H : Region n} (m : H ∈ regions k hn hj x) :
    let v := representative k hn hj x H
    ∃ b, H b ∧ prior k j x b ∧ regionWeight k hn hj x H =
      (∏ i, atom k (v.r i) (b i)) *
        ((∏ i, feeAt v i) / ∏ i ∈ (exactSnapshot v).keep, feeAt v i) := by
  obtain ⟨b,hb,g⟩ := builtFrom k hn hj x m
  have e := generatedPrice _ _ g
  rw [(represents k hn hj x m).1] at e
  refine ⟨b,hb,?_,?_⟩
  · obtain ⟨h,_⟩ := g
    exact h
  · simp only [regionWeight,e,leave_cost]
#print axioms regionFormula
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

theorem refreeze {r : ℕ} {y z : Ticket} (h : frozen k r y z) :
    frozen k r y = frozen k r z := by
  funext w
  apply propext
  constructor
  · intro m
    exact ⟨fun t ht => (m.1 t ht).trans (h.1 t ht).symm,
      fun t ht => (m.2.1 t ht).trans (h.2.1 t ht).symm,m.2.2.trans h.2.2.symm⟩
  · intro m
    exact ⟨fun t ht => (m.1 t ht).trans (h.1 t ht),
      fun t ht => (m.2.1 t ht).trans (h.2.1 t ht),m.2.2.trans h.2.2⟩

def atStop (k : Fin 3) (x : Ticket) (r : ℕ) (y : Ticket) :=
  if r = 0 then (fun z => Event.owner k z ≠ Event.owner k x) else frozen k r y

theorem normalize {b : Bucket n} {a : Schedule n j} {owner i : Fin n}
    (z : Exit k x b a owner i) {y : Ticket} (hit : z.H y) :
    z.H = atStop k x z.stopAt y := by
  cases z with
  | unused off clear => rfl
  | follow same =>
    rw [atStop,Exit.stopAt,if_neg (by omega : j+1 ≠ 0)]
    exact refreeze (show frozen k (j+1) (b i) y from hit)
  | gone r d ok latest =>
    have h := ok.1
    cases r with
    | zero => omega
    | succ r => exact refreeze (show frozen k (r+1) (b i) y from hit)

theorem rebuild {v : Population k n j x} {b y : Bucket n} (g : generated v b)
    (hit : history v.H y) : v.H = fun i => atStop k x (v.r i) (y i) := by
  obtain ⟨h,a,f,s,_,_,rfl⟩ := g
  exact funext fun i => normalize (s i) (hit i)

variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)
def ends (H : Region n) := (representative k hn hj x H).r

theorem sameEnds {H G : Region n} {y : Bucket n}
    (h : H ∈ regions k hn hj x) (g : G ∈ regions k hn hj x)
    (a : H y) (b : G y) (eq : ends k hn hj x H = ends k hn hj x G) : H = G := by
  obtain ⟨_,_,h₁⟩ := builtFrom k hn hj x h
  obtain ⟨_,_,g₁⟩ := builtFrom k hn hj x g
  have eh := (represents k hn hj x h).1
  have eg := (represents k hn hj x g).1
  have h₂ := rebuild h₁ (y:=y) (by rw [eh];exact a)
  have g₂ := rebuild g₁ (y:=y) (by rw [eg];exact b)
  rw [←eh,←eg,h₂,g₂]
  unfold ends at eq
  rw [eq]

#print axioms sameEnds
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
