import Uniform2754OrdinaryHistoryProbeRimSpot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcFreeProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def side (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (b : Bool) :=
  spot (n:=0) w lo (by omega) (if b then 1 else 0)

theorem sideStamp (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (b : Bool) :
    stamp (side w lo hi b)=t := by unfold side;simp only [spotTime,Nat.add_zero]

theorem sidePt (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (b : Bool) :
    pt (side w lo hi b)=incoming (w.site t) b := by
  unfold side
  rw [spotSite]
  apply Fin.ext
  cases b <;> simp [mark,incoming] <;> omega

theorem sideWhich (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (b : Bool) :
    which (side w lo hi b)=b := by
  rw [which,sideStamp,sidePt]
  cases b
  · apply decide_eq_false
    intro e
    have p := congrArg Fin.val e
    simp [incoming] at p
    omega
  exact decide_eq_true rfl

theorem sideBill (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (b : Bool) (U : Span) (Q : Finset Probe) :
    localBill v ranks w t U Q (side w lo hi b) =
      if U b=0 then localFee v ranks (side w lo hi b) Q else 1 := by
  rw [localBill,sideStamp,Nat.sub_self]
  have h : flagged U (w.site t) 0 (pt (side w lo hi b)) ↔ ¬ U b=0 := by
    unfold side
    rw [spotSite,flaggedAt U _ (by decide) (Nat.le_of_lt_succ (Fin.isLt _))]
    cases b <;> simp [Bool.exists_bool,offset] <;> omega
  simp only [h,ite_not]

theorem two (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (U : Span) (Q : Finset Probe) :
    (∑ u ∈ primaryAt w t,localBill v ranks w t U Q u) =
      ∑ b : Bool,if U b=0 then localFee v ranks (side w lo hi b) Q else 1 := by
  have p := sumLayer (n:=0) w lo (by omega) (localBill v ranks w t U Q)
  refine p.trans ?_
  change (∑ i : Fin 2,localBill v ranks w t U Q (spot (n:=0) w lo (by omega) i)) = _
  rw [Fin.sum_univ_two,Fintype.sum_bool,add_comm]
  exact congrArg₂ (·+·) (sideBill v ranks w lo hi true U Q) (sideBill v ranks w lo hi false U Q)
end

section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcEndProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def blankCols (w : Path) (u : StampKey w) (Q : Finset Probe) :=
  (univ : Finset PhysicalRanks.Column).filter fun c =>
    ∀ q ∈ Q, ¬ atGuard ranks w u c q

theorem blankEq (tot : ∑ j,v j=1) (lo : 44 ≤ stamp u) :
    localFee v ranks u Q = 1 - ((blankCols ranks w u Q).card : ℚ)/1020 := by
  have far : 8-u.val.1.val=0 := by unfold stamp at lo;omega
  rw [localFee,Fintype.sum_prod_type]
  simp only [localTest,if_neg (not_lt.mpr lo),far,pow_zero,one_mul,
    sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_smul]
  have eq (c : PhysicalRanks.Column) :
      (∑ j, if ∀ q ∈ Q, ¬ atGuard ranks w u c q then (0:ℚ) else v j/1020) =
      1/1020 - (if ∀ q ∈ Q, ¬ atGuard ranks w u c q then 1/1020 else (0:ℚ)) := by
    by_cases m : ∀ q ∈ Q, ¬ atGuard ranks w u c q
    · simp only [if_pos m,sum_const_zero,sub_self]
    simp only [if_neg m,←sum_div,tot,sub_zero]
  simp_rw [eq]
  rw [sum_sub_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_univ,PhysicalRanks.cardColumn,blankCols]
  push_cast
  ring
#print axioms blankEq
def available (U : Span) (u : StampKey w) (Q : Finset Probe) :=
  if flagged U (w.site 44) (stamp u-44) (pt u) then 0 else (blankCols ranks w u Q).card

def five (w : Path) (U : Span) (Q : Finset Probe) :=
  (∑ j : Fin 2,available ranks U (spot (t:=44) (n:=0) w (by decide) (by decide) j) Q) +
  (∑ j : Fin 3,available ranks U (spot (t:=44) (n:=1) w (by decide) (by decide) j) Q)

theorem guardPanel (tot : ∑ j,v j=1) (w : Path) (U : Span) (Q : Finset Probe) :
    compute v ranks w Q U 44 [] = 5-(five ranks w U Q:ℚ)/1020 := by
  have p : (∑ u ∈ activeAt w 44,(available ranks U u Q:ℚ))=(five ranks w U Q:ℚ) := by
    rw [sumGuard,five,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  have k : (∑ _u ∈ activeAt w 44,(1:ℚ)) = 5 := by
    rw [sumGuard]
    simp only [sum_const,card_univ,Fintype.card_fin]
    norm_num
  rw [compute,←p,←k,sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro u hu
  rw [localBill,available,blankEq v ranks tot (liveMark.mp hu).1]
  split <;> simp
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcOrientProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def quietFee (u : StampKey w) (Q : Finset Probe) :=
  ∑ z : Pattern u.val,∑ j,if ∀ q ∈ Q,¬ localTest ranks u z j q
    then v j / (2^(8-u.val.1.val) * 1020) else 0

theorem complement (tot : ∑ j,v j=1) (u : StampKey w) (Q : Finset Probe) :
    localFee v ranks u Q + quietFee v ranks u Q=1 := by
  rw [localFee,quietFee,←sum_add_distrib]
  calc
    _ = ∑ _z : Pattern u.val, (1:ℚ) / (2^(8-u.val.1.val) * 1020) := by
      apply sum_congr rfl
      intro z _
      rw [←sum_add_distrib,←tot,sum_div]
      apply sum_congr rfl
      intro j _
      split <;> simp
    _ = 1 := by
      rw [sum_const,nsmul_eq_mul,card_univ]
      simp only [Pattern,Fintype.card_prod,Fintype.card_fun,PhysicalRanks.cardRank,
        Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
      norm_num

abbrev Glyph := Bool × Bool × Bool
def orient (b : Bool) (p : Label) : Glyph := (p.1,p.2 (!b),p.2 b)
def balance (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (s : Glyph) (Q : Finset Probe) :=
  (if s.2.1 then quietFee v ranks (side w lo hi (!(w.dir t))) Q else 0) +
  (if s.2.2 then quietFee v ranks (side w lo hi (w.dir t)) Q else 0)

theorem oriented (tot : ∑ j,v j=1) (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44)
    (p : Label) (Q : Finset Probe) :
    (∑ u ∈ primaryAt w t,localBill v ranks w t (unpack p) Q u) =
      2-balance v ranks w lo hi (orient (w.dir t) p) Q := by
  rw [two v ranks w lo hi,Fintype.sum_bool]
  have h (b : Bool) :
      (if unpack p b=0 then localFee v ranks (side w lo hi b) Q else 1) =
      1-(if p.2 b then quietFee v ranks (side w lo hi b) Q else 0) := by
    cases e : p.2 b <;> simp [unpack,e]
    exact eq_sub_of_add_eq (complement v ranks tot _ _)
  rw [h,h,balance,orient]
  generalize w.dir t = b
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> ring
#print axioms oriented
def gains (w : Path) (B : Finset Probe) (V : Span) : ℕ → List Label → ℚ
  | _,[] => (five ranks w V B:ℚ)/1020
  | t,p::L =>
    (if h : 36 ≤ t ∧ t ≤ 44 then
      balance v ranks w h.1 h.2 (orient (w.dir t) p) (tags B t (p::L))
     else 0) + gains w B V (t+1) L

theorem gainEq (tot : ∑ j,v j=1) (w : Path) (B : Finset Probe) (V : Span)
    (L : List Label) (lo : 36 ≤ t) (time : t+L.length=44) :
    compute v ranks w B V t L = 5+2*(L.length:ℚ)-gains v ranks w B V t L := by
  induction L generalizing t with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at time
    subst t
    rw [guardPanel v ranks tot,gains]
    simp
  | cons p L ih =>
    simp only [List.length_cons] at time
    have hi : t ≤ 44 := by omega
    rw [compute,gains,dif_pos (And.intro lo hi),oriented v ranks tot w lo hi,
      ih (by omega) (by omega),List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

def score (w : Path) (e : Key) :=
  (235:ℚ) - e.1.count + gains v ranks w e.2 e.1.last 36 e.1.program

def numerator (w : Path) (n k : ℕ) (e : Key) :=
  centerCount v ranks w e ^ n * (score v ranks w e/256)^k

theorem atRadius (tot : ∑ j,v j=1) (w : Path) (n k : ℕ) (S : Finset Probe) :
    paired w S (meanRate v ranks (1/256) w n k) =
      paired w S (numerator v ranks w n k) := by
  rw [compact,←pairs,←pairs]
  apply sum_congr rfl
  intro D _
  have l : (ticket w D).1.program.length=8 := compiledLength _ _ _ _ _
  rw [localValue,measure,gainEq v ranks tot w _ _ _ le_rfl (by rw [l]),l,
    numerator,score]
  push_cast
  ring
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
