import Uniform2754OrdinaryHistoryProbeLedger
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
def needed (j : ℕ) : Probe → Prop
  | .early i _ => i<j
  | .later i ys => j ≤ i ∧ i<44 ∧ ys.length=45-i
  | .last _ => True
  | .cover _ => False

def selected (j : ℕ) (b : Bool) (q : Probe) :=
  needed j q ∨ (b=true ∧ q=.early j false)

def firstLoss (j : ℕ) (m : Claims) (b : Bool) :=
  ¬m (.early j b) ∧ ∀ q,selected j b q → m q

variable (j : ℕ) (m : Claims)
theorem whichLoss (hj : j<44) :
    enough j m ↔ ∃ b,firstLoss j m b := by
  constructor
  · rintro ⟨_,bad,past,future,last⟩
    have supply (q : Probe) (hq : needed j q) : m q := by
      cases q with
      | early i b => exact past i hq b
      | later i ys => exact future i hq.1 hq.2.1 ys hq.2.2
      | last i => exact last i
      | cover => exact False.elim hq
    by_cases h : m (.early j false)
    · refine ⟨true,fun e => bad (by intro b;cases b <;> assumption),?_⟩
      rintro q (hq|⟨_,rfl⟩)
      · exact supply q hq
      exact h
    exact ⟨false,h,fun q hq => supply q (hq.resolve_right (by simp))⟩
  rintro ⟨b,miss,pass⟩
  exact ⟨hj,fun e => miss (e b),fun i l u => pass (.early i u) (Or.inl l),
    fun i l h ys t => pass (.later i ys) (Or.inl ⟨l,h,t⟩),
    fun i => pass (.last i) (Or.inl trivial)⟩

theorem disjointLoss (a : firstLoss j m false) (b : firstLoss j m true) : False :=
  a.1 (b.2 _ (Or.inr ⟨rfl,rfl⟩))

theorem splitLoss (hj : j<44) :
    Masks.ind (enough j m) = ∑ b,Masks.ind (firstLoss j m b) := by
  rw [whichLoss _ _ hj,Fintype.sum_bool]
  by_cases h : firstLoss j m false
  · simp [Masks.ind,h,show ¬firstLoss j m true from disjointLoss _ _ h,show ∃ b,firstLoss j m b from ⟨_,h⟩]
  have t : (∃ b,firstLoss j m b) ↔ firstLoss j m true := by
    constructor
    · rintro ⟨b,e⟩
      cases b
      · exact False.elim (h e)
      exact e
    exact fun e => ⟨true,e⟩
  simp [Masks.ind,h,t]

#print axioms whichLoss
#print axioms splitLoss
variable (k : Fin 3) (j : ℕ) (r : Ticket)
def probeSweep (b : Bool) : ℕ → Finset Probe → ℚ
  | 0,U => Masks.ind (U=∅)
  | n+1,U => avg fun a : Ticket =>
      if probe k j r a (.early j b) then 0 else
        probeSweep b n (U.filter (fun q => ¬probe k j r a q))

def unpaid (x : Claims) (b : Bool) (U : Finset Probe) (n : ℕ) :=
  if x (.early j b) then (0 : ℚ) else
    probeSweep k j r b n (U.filter fun q => ¬x q)

theorem probeSweepNN (b : Bool) (n : ℕ) (U : Finset Probe) : 0 ≤ probeSweep k j r b n U := by
  induction n generalizing U with
  | zero => rw [probeSweep,Masks.ind];split <;> norm_num
  | succ n ih =>
    rw [probeSweep,avg]
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro a _
    split
    · exact le_rfl
    exact ih _

theorem unpaidNN (x : Claims) (b : Bool) (U : Finset Probe) (n : ℕ) :
    0 ≤ unpaid k j r x b U n := by
  unfold unpaid
  split
  · exact le_rfl
  exact probeSweepNN ..

theorem advance (x : Claims) (b : Bool) (U : Finset Probe) (n : ℕ) :
    unpaid k j r x b U (n+1) =
    avg (fun a => unpaid k j r (combineProbe x (probe k j r a)) b U n) := by
  by_cases e : x (.early j b)
  · simp only [unpaid,combineProbe,e,true_or,if_true]
    exact (avgConst _).symm
  rw [unpaid,if_neg e,probeSweep]
  apply congrArg avg
  funext a
  simp only [unpaid,combineProbe,e,false_or,not_or,filter_filter]

variable (U : Bool → Finset Probe)
def probeProjected (n : ℕ) (x : Claims) := ∑ b,unpaid k j r x b (U b) n

theorem solveProjection (hj : j<44) (need : ∀ b,∀ q ∈ U b,selected j b q)
    (n : ℕ) (x : Claims) :
    billFrom k j r x n ≤ probeProjected k j r U n x := by
  induction n generalizing x with
  | zero =>
    rw [billFrom,atZero,splitLoss _ _ hj]
    apply sum_le_sum
    intro b _
    by_cases e : firstLoss j x b
    · have z : ((U b).filter fun q => ¬x q) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q h
        exact (mem_filter.mp h).2 (e.2 q (need b q (mem_filter.mp h).1))
      rw [unpaid,if_neg e.1,z,probeSweep,Masks.ind,if_pos e,Masks.ind,if_pos rfl]
    rw [Masks.ind,if_neg e]
    exact unpaidNN ..
  | succ n ih =>
    rw [billStep]
    apply (avgMono (fun a => ih (combineProbe x (probe k j r a)))).trans_eq
    unfold probeProjected
    rw [avgSeries]
    exact sum_congr rfl fun b _ => (advance _ _ _ _ _ _ _).symm
end

structure Screen (j : ℕ) where
  U : Bool → Finset Probe
  need : ∀ b,∀ q ∈ U b,selected j b q

variable (k : Fin 3) (j : ℕ) (r : Ticket) (s : Screen j)
def screened : Ledger k j r Claims where
  tag x y := x=y
  empty := fun _ => False
  seed := rfl
  quote n x := if j<44 then probeProjected k j r s.U n x else 0
  stop := by
    rintro x _ rfl
    split
    · rename_i hj
      have e := solveProjection k j r s.U hj s.need 0 x
      rw [billFrom,atZero] at e
      exact e
    rename_i h
    rw [Masks.ind,if_neg (fun e => h e.1)]
  add := by
    rintro n x _ rfl
    refine ⟨fun a => combineProbe x (probe k j r a),fun _ => rfl,?_⟩
    by_cases h : j<44
    · simp only [if_pos h,probeProjected]
      rw [avgSeries]
      exact le_of_eq (sum_congr rfl fun b _ => (advance _ _ _ _ _ _ _).symm)
    simp only [if_neg h,avgConst]
    exact le_rfl

theorem screenStart (n : ℕ) (hj : j<44) :
    (screened k j r s).quote n (screened k j r s).empty =
      ∑ b,probeSweep k j r b n (s.U b) := by
  simp [screened,hj,probeProjected,unpaid]

def screenBook (S : ∀ (_ : Fin 3) (j : ℕ) (_ : Ticket),Screen j) : Ledgers Claims :=
  fun k j r => screened k j r (S k j r)
end

variable (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool)

def avoids (a : Ticket) (T : Finset Probe) :=
  ¬probe k j r a (.early j b) ∧ ∀ q ∈ T,¬probe k j r a q

def singleAvoid (T : Finset Probe) := avg fun a => Masks.ind (avoids k j r b a T)
def signedRow (n : ℕ) (T : Finset Probe) :=
  (-1:ℚ)^T.card*(singleAvoid k j r b T)^n

theorem removeHits (U : Finset Probe) (a : Ticket) (c : Finset Probe → ℚ) :
    (if probe k j r a (.early j b) then 0 else
      ∑ T ∈ (U.filter fun q => ¬probe k j r a q).powerset,c T) =
    ∑ T ∈ U.powerset,c T * Masks.ind (avoids k j r b a T) := by
  by_cases e : probe k j r a (.early j b)
  · simp [e,Masks.ind,avoids]
  have s : (U.filter fun q => ¬probe k j r a q).powerset =
      U.powerset.filter (fun T => avoids k j r b a T) := by
    ext T
    rw [mem_filter,mem_powerset,mem_powerset,avoids]
    constructor
    · intro h
      exact ⟨fun q hq => (mem_filter.mp (h hq)).1,e,fun q hq => (mem_filter.mp (h hq)).2⟩
    rintro ⟨t,_,h⟩ q hq
    exact mem_filter.mpr ⟨t hq,h q hq⟩
  rw [if_neg e,s,sum_filter]
  simp [Masks.ind,mul_ite]

theorem signedSweep (n : ℕ) (U : Finset Probe) :
    probeSweep k j r b n U = ∑ T ∈ U.powerset,signedRow k j r b n T := by
  induction n generalizing U with
  | zero =>
    have e : (∏ _ ∈ U,(1+(-1:ℚ))) = ∑ T ∈ U.powerset,∏ _ ∈ T,(-1:ℚ) := prod_one_add U
    simp only [prod_const] at e
    simp only [probeSweep,signedRow,pow_zero,mul_one,←e]
    by_cases h : U=∅
    · simp [Masks.ind,h]
    simp [Masks.ind,h,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]
  | succ n ih =>
    rw [probeSweep]
    simp_rw [ih,removeHits k j r b U _ (signedRow k j r b n)]
    unfold avg
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun T _ => ?_
    rw [←mul_sum,mul_div_assoc]
    change signedRow k j r b n T * singleAvoid k j r b T = _
    rw [signedRow,signedRow,pow_succ _ n,mul_assoc]
end

section
inductive Atom where
  | turn (t : ℕ)
  | pair (t : ℕ) (x : Site)
  | last (i : Fin 4)
  | cover (z : ℤ)

deriving DecidableEq

def tests : List Bool → ℕ → Site → Finset Atom
  | [],_,_ => ∅
  | b::ys,t,x => insert (.pair t (step x b)) (tests ys (t+1) (step x b))

variable (k : Fin 3) (j : ℕ) (r a : Ticket)

def fires : Atom → Prop
  | .turn i => directBit k r a i
  | .pair i x => Pair ((Event.path k a).site i) x
  | .last i => Masks.supplies (Event.terminal k a) (Event.terminal k r) i
  | .cover z => probe k j r a (.cover z)

def compileProbe : Probe → Finset Atom
  | .early i b => if i ≤ j then {.turn i,.pair (i+1) (step (Sibling (Event.path k r) i) b)} else ∅
  | .later i ys => if j ≤ i ∧ i<44 ∧ ys.length=45-i then
    insert (.turn i) (tests ys (i+1) (Sibling (Event.path k r) i)) else ∅
  | .last i => {.last i}
  | .cover z => {.cover z}

theorem testsHit (ys : List Bool) (t : ℕ) (x : Site) :
    branchHit (solo k a) () ys t x ↔ ∃ z ∈ tests ys t x,fires k j r a z := by
  induction ys generalizing t x with
  | nil => simp [branchHit,tests]
  | cons b ys ih =>
    rw [branchHit,tests,ih,exists_mem_insert]
    rfl

theorem probeHit (q : Probe) :
    probe k j r a q ↔ ∃ z ∈ compileProbe k j r q,fires k j r a z := by
  cases q with
  | early i b =>
    by_cases h : i ≤ j <;> simp [probe,compileProbe,h,fires]
  | later i ys =>
    rw [probe,compileProbe,testsHit k j r a]
    split
    · rename_i h
      simp [h.1,h.2.1,h.2.2,fires]
    simp
    tauto
  | last => simp [compileProbe,fires,probe]
  | cover => simp [compileProbe,fires]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

def allowedAtom : Atom → Prop
  | .turn i => i<44
  | .pair i _ => i ≤ 45
  | .last _ => True
  | .cover _ => False

theorem testsValid (ys : List Bool) (t : ℕ) (x : Site)
    (e : t+ys.length ≤ 46) : ∀ z ∈ tests ys t x,allowedAtom z := by
  induction ys generalizing t x with
  | nil => simp [tests]
  | cons b ys ih =>
    rw [tests]
    intro z h
    rw [List.length_cons] at e
    rcases mem_insert.mp h with rfl|v
    · exact show t ≤ 45 by omega
    exact ih _ _ (by omega) _ v

variable (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool) (T : Finset Probe)
def batchAtoms := (insert (.early j b) T).biUnion (compileProbe k j r)

theorem validBatch (hj : j<44) (need : ∀ q ∈ T,selected j b q) :
    ∀ z ∈ batchAtoms k j r b T,allowedAtom z := by
  intro z hz
  obtain ⟨q,hq,h⟩ := mem_biUnion.mp hz
  have notCover (u : ℤ) : q ≠ .cover u := by
    rintro rfl
    rcases mem_insert.mp hq with e|e
    · contradiction
    rcases need _ e with d|⟨_,d⟩
    · exact d
    contradiction
  cases q with
  | early i d =>
    rw [compileProbe] at h
    split at h
    · rename_i e
      rcases mem_insert.mp h with rfl|g
      · exact show i<44 by omega
      rw [mem_singleton] at g
      subst z
      exact show i+1 ≤ 45 by omega
    simp at h
  | later i ys =>
    rw [compileProbe] at h
    split at h
    · rename_i e
      rcases mem_insert.mp h with rfl|g
      · exact e.2.1
      exact testsValid ys (i+1) _ (by omega) _ g
    simp at h
  | last i =>
    rw [compileProbe,mem_singleton] at h
    subst z
    exact trivial
  | cover z => exact (notCover z rfl).elim

theorem batchIff (a : Ticket) : avoids k j r b a T ↔
    ∀ z ∈ batchAtoms k j r b T,¬fires k j r a z := by
  constructor
  · rintro ⟨e,g⟩ z hz h
    obtain ⟨q,hq,hz⟩ := mem_biUnion.mp hz
    have hit := (probeHit k j r a q).mpr ⟨_,hz,h⟩
    rcases mem_insert.mp hq with rfl|t
    · exact e hit
    exact g _ t hit
  intro h
  have l (q) (hq : q ∈ insert (.early j b) T) : ¬probe k j r a q := by
    intro e
    obtain ⟨z,hz,m⟩ := (probeHit k j r a q).mp e
    exact h _ (mem_biUnion.mpr ⟨q,hq,hz⟩) m
  exact ⟨l _ (mem_insert_self ..),fun q hq => l _ (mem_insert_of_mem hq)⟩
end

section
variable (k : Fin 3) (j : ℕ) (r : Ticket) (D : Finset Atom)

def skipPairs (t : ℕ) (s : Site) := ∀ x,.pair t x ∈ D → ¬Pair s x

def safeTurn (t : ℕ) (s : Site) (u : Bool) (d : ℕ) :=
  skipPairs D t s ∧ (.turn t ∈ D →
    step s u ≠ Sibling (Event.path k r) t ∧
    (step s (!u) = Sibling (Event.path k r) t → d < Event.digits r t))

def endSafe (e : End) :=
  skipPairs D 44 e.x ∧ skipPairs D 45 e.mid ∧
    ∀ i,.last i ∈ D → ¬Masks.supplies e (Event.terminal k r) i

theorem turnIff (a : Ticket) (t : ℕ) :
    ¬directBit k r a t ↔
    step ((Event.path k a).site t) (Event.turn a t) ≠ Sibling (Event.path k r) t ∧
    (step ((Event.path k a).site t) (!(Event.turn a t)) = Sibling (Event.path k r) t →
      Event.digits a t < Event.digits r t) := by
  change ¬((∃ _ : Unit,(Event.path k a).site (t+1) = Sibling (Event.path k r) t) ∨
    ∃ _ : Unit,step ((Event.path k a).site t) (!(Event.turn a t)) = Sibling (Event.path k r) t ∧ Event.digits r t ≤ Event.digits a t) ↔ _
  rw [Path.follows]
  simp only [not_or,exists_const,not_and,not_le]
  <;> rfl

theorem endMid (a : Ticket) :
    (Event.terminal k a).mid = (Event.path k a).site 45 := ((Event.path k a).follows 44).symm

theorem rowIff (a : Ticket) (valid : ∀ z ∈ D,allowedAtom z) :
    (∀ z ∈ D,¬fires k j r a z) ↔
    (∀ t < 44,safeTurn k r D t ((Event.path k a).site t) (Event.turn a t) (Event.digits a t)) ∧
    endSafe k r D (Event.terminal k a) := by
  constructor
  · intro e
    refine ⟨fun t _ => ⟨fun x hx => e _ hx,fun h => (turnIff k r a t).mp (e _ h)⟩,
      fun x hx => e _ hx,?_,fun i hi => e _ hi⟩
    rw [endMid]
    exact fun x hx => e _ hx
  rintro ⟨old,l,m,h⟩ z hz
  have v := valid z hz
  cases z with
  | turn i => exact (turnIff k r a i).mpr ((old i v).2 hz)
  | last i => exact h i hz
  | cover => exact False.elim v
  | pair i x =>
    have t : i ≤ 45 := v
    rcases show i<44 ∨ i=44 ∨ i=45 by omega with d|rfl|rfl
    · exact (old i d).1 x hz
    · exact l x hz
    rw [endMid] at m
    exact m x hz
end

variable (k : Fin 3) (r : Ticket) (D : Finset Atom)
def noRankHit (p : Path) (b : Fin 11) (z : Fin (radix b.val)) :=
  ∀ i : Fin 4, let t := 4*b.val+i.val
    safeTurn k r D t (p.site t) (p.dir t) (digitAt _ z t)

def clearPath (p : Path) (u : Vector11) :=
  ∀ t < 44,safeTurn k r D t (p.site t) (p.dir t) (Paths.ordinary u t)

theorem wordSlots (p : Path) (u : Vector11) :
    clearPath k r D p u ↔ ∀ b,noRankHit k r D p b (u b) := by
  constructor
  · intro h b i
    have f := h (4*b.val+i.val) (by omega)
    rw [ordinaryAt u _ b (by omega)] at f
    exact f
  intro h t ht
  let b : Fin 11 := ⟨t/4,by omega⟩
  let i : Fin 4 := ⟨t%4,by omega⟩
  have e := h b i
  dsimp only at e
  rw [show 4*b.val+i.val=t by dsimp [b,i];omega] at e
  rw [ordinaryAt u t b rfl]
  exact e

def clearRate (p : Path) (b : Fin 11) :=
  avg fun z => Masks.ind (noRankHit k r D p b z)

theorem clearProduct (p : Path) :
    avg (fun u => Masks.ind (clearPath k r D p u)) =
    ∏ b,clearRate k r D p b := by
  simp_rw [wordSlots,Masks.allProduct]
  unfold clearRate avg
  rw [prod_div_distrib,Fintype.prod_sum (fun b z => Masks.ind (noRankHit k r D p b z))]
  simp only [Vector11,Fintype.card_pi,Nat.cast_prod]
end

section
variable (k : Fin 3) (r : Ticket) (D : Finset Atom)

def clearEnd (x : Site) :=
  avg fun z : PhysicalRanks.Column => Masks.ind (endSafe k r D (PhysicalRanks.realize x z))

def corePrice :=
  avg fun c : Core k =>
    (∏ b,clearRate k r D (routeOf k c) b)*clearEnd k r D ((routeOf k c).site 44)

theorem onTicket (a : Ticket) :
    clearPath k r D (routeOf k (draw k a).1) (draw k a).2.1 ↔
    ∀ t<44,safeTurn k r D t ((Event.path k a).site t) (Event.turn a t) (Event.digits a t) := by
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [drawSite _ _ _ ht.le,sameDir _ _ _ ht]
  rfl

def packedMask (v : Core k × Vector11 × PhysicalRanks.Column × Event.Other k) : ℚ :=
  Masks.ind (clearPath k r D (routeOf k v.1) v.2.1) *
    Masks.ind (endSafe k r D (PhysicalRanks.realize ((routeOf k v.1).site 44) v.2.2.1))

theorem packedMean : avg (packedMask k r D) = corePrice k r D := by
  rw [avgProd]
  apply congrArg avg
  funext c
  rw [avgProd,←clearProduct]

  have single (u : Vector11) :
      avg (fun x => packedMask k r D (c,u,x)) =
      Masks.ind (clearPath k r D (routeOf k c) u) * clearEnd k r D ((routeOf k c).site 44) := by
    rw [avgProd]
    unfold packedMask
    dsimp only
    simp_rw [avgConst]
    rw [avgTimes]
    rfl
  simp_rw [single]
  conv => rhs;rw [mul_comm,←avgTimes]
  apply congrArg avg
  funext u
  exact mul_comm _ _

theorem avoidProduct (j : ℕ) (b : Bool) (T : Finset Probe)
    (hj : j<44) (need : ∀ q ∈ T,selected j b q) :
    singleAvoid k j r b T = corePrice k r (batchAtoms k j r b T) := by
  rw [←packedMean,avgCongr (draw k).symm]
  apply congrArg avg
  funext a
  rw [packedMask,Equiv.symm_symm,sameEnd,onTicket,batchIff,rowIff _ _ _ _ _ (validBatch k j r b T hj need)]
  simp only [Masks.ind]
  split_ifs <;> simp_all
end

variable (k : Fin 3) (i : Fin 11) (c : Core k) (v : Bits 4)
def letter : Bits 4 := fun a => c.2 ⟨4*i.val + a.val,by omega⟩
def redraw : Core k :=
  (c.1,fun a => if a.val/4=i.val then v ⟨a.val%4,by omega⟩ else c.2 a)

theorem recover : letter k i (redraw k i c v) = v := by
  funext a
  unfold letter redraw
  dsimp only
  rw [if_pos (by omega : (4*i.val+a.val)/4=i.val)]
  exact congrArg v (Fin.ext (by dsimp;omega))

theorem twice : redraw k i (redraw k i c v) (letter k i c) = c := by
  refine Prod.ext rfl ?_
  funext a
  unfold redraw letter
  dsimp only
  split
  · exact congrArg c.2 (Fin.ext (by dsimp;omega))
  rfl

def switchWord : Core k × Bits 4 ≃ Core k × Bits 4 where
  toFun y := (redraw k i y.1 y.2,letter k i y.1)
  invFun y := (redraw k i y.1 y.2,letter k i y.1)
  left_inv y := by dsimp only;rw [twice,recover]
  right_inv y := by dsimp only;rw [twice,recover]

theorem refresh (F : Core k → ℚ) :
    avg F = avg (fun x : Core k => avg (fun v => F (redraw k i x v))) := by
  have e := avgCongr (switchWord k i) (fun z => F z.1)
  rw [avgProd (A:=Core k) (B:=Bits 4)] at e
  simp_rw [avgConst] at e
  rw [avgProd (A:=Core k) (B:=Bits 4)] at e
  exact e

theorem letterDir (a : Fin 4) :
    (routeOf k c).dir (4*i.val+a.val) = letter k i c a := by
  simp only [routeOf,dif_pos (by omega : 4*i.val+a.val<44)]
  rfl

theorem redrawPast (t : ℕ) (ht : t < 4*i.val) :
    (routeOf k (redraw k i c v)).dir t = (routeOf k c).dir t := by
  simp only [routeOf,dif_pos (by omega : t<44),redraw,if_neg (by omega : t/4≠i.val)]

theorem redrawPos (t : ℕ) (ht : t ≤ 4*i.val) :
    (routeOf k (redraw k i c v)).site t = (routeOf k c).site t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Path.follows,Path.follows,ih (by omega),redrawPast _ _ _ _ _ (by omega)]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
