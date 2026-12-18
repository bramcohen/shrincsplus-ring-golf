import Uniform2754OrdinaryHistoryProbeRimBlank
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
#print axioms atRadius
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
