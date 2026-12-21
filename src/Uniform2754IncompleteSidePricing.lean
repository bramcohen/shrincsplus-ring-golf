import Uniform2754IncompleteSideBridge
import Uniform2754IncompleteSideCross
import Uniform2754IncompleteSideNumbers
import Uniform2754IncompleteSideUnits
import Uniform2754IncompleteSideChoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem


private theorem shifted (w a b s : ℕ) :
    let off := (a%2049 + 2049 - b%2049)%2049
    (if 2049 ≤ s then w else min (w-off) s + min w (off+s-2049)) =
      countHits w ((a:ℤ)-b) s := by
  dsimp only
  unfold countHits
  have e : (↑((a%2049+2049-b%2049)%2049) : ℤ) = ((a:ℤ)-b)%2049 := by omega
  split_ifs <;> omega

theorem naturalHits (L y i : ℕ) (u : Spot) (age : u.1 < 11) (pos : 0 ≤ u.2) :
    _root_.Uniform2754.SideEval.count L y u.1 u.2.toNat i = hitsAt y L u i := by
  unfold _root_.Uniform2754.SideEval.count
  dsimp only
  rw [shifted]
  unfold hitsAt intervalStart
  rw [show 11+i-u.1 = 10-u.1+i+1 by omega,size_succ]
  unfold size
  push_cast
  rw [Int.toNat_of_nonneg pos]
  congr 1
  ring

#print axioms naturalHits
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly


namespace Uniform2754.SideEval
open Finset
set_option maxHeartbeats 1600000

def excess (L stop j x i cut : ℕ) (k : ℕ) :=
  count L stop j x (i+k) * (2^(j-(i+k))-cut)

theorem paidBound (L stop j x fuel i c : ℕ) :
    ∃ cut : ℕ, cut ≤ 2^(j-i) ∧
      c*cut + ∑ k ∈ range fuel, excess L stop j x i cut k ≤ paid L stop j x fuel i c := by
  induction fuel generalizing i c with
  | zero => exact ⟨0, Nat.zero_le _, by simp [paid]⟩
  | succ fuel ih =>
    rw [paid]
    split
    · refine ⟨2^(j-i),le_rfl,?_⟩
      rw [sum_eq_zero,add_zero]
      intro k _
      have e : (2:ℕ)^(j-(i+k)) ≤ 2^(j-i) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [excess,Nat.sub_eq_zero_of_le e,mul_zero]
    rename_i h
    have hc : count L stop j x i ≤ c := by omega
    obtain ⟨v,hv,lim⟩ := ih (i+1) (c-count L stop j x i)
    have le : v ≤ 2^(j-i) := hv.trans (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨v,le,?_⟩
    rw [sum_range_succ']
    have step (k) : excess L stop j x i v (k+1) = excess L stop j x (i+1) v k := by
      unfold excess
      rw [show i+(k+1) = i+1+k by omega]
    simp only [step]
    have eq : excess L stop j x i v 0 = count L stop j x i * (2^(j-i)-v) := rfl
    rw [eq,Nat.mul_sub]
    rw [Nat.sub_mul] at lim
    have h1 := Nat.mul_le_mul_right v hc
    have h2 := Nat.mul_le_mul_left (count L stop j x i) le
    omega

#print axioms paidBound
end Uniform2754.SideEval

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward

private theorem clipped (n : ℕ) :
    min ((1/2:ℚ)^n) (1/24) = 1/(max 24 (2^n:ℕ) : ℚ) := by
  rw [div_pow,one_pow]
  push_cast
  rcases le_total (24:ℚ) (2^n) with h|h
  · rw [max_eq_right h,min_eq_left (one_div_le_one_div_of_le (by norm_num) h)]
  rw [max_eq_left h,min_eq_right (one_div_le_one_div_of_le (by positivity) h)]

private theorem edge (n : ℕ) :
    max (1:ℚ) (24*(1/2:ℚ)^n) = (max (2^n) 24 : ℕ) / (2:ℚ)^n := by
  rw [div_pow,one_pow,←mul_div_assoc,mul_one]
  push_cast
  rw [←max_div_div_right (by positivity : (0:ℚ) ≤ 2^n),div_self (by positivity)]

theorem basePrice (p : ℕ) (z : Spot) (hz : z ∈ slotsHere 1 11) :
    let a := _root_.Uniform2754.SideEval.base z.1 z.2.toNat p
    0 < a.2 ∧ basic ((p:ℚ)/1000) z = (a.1:ℚ)/a.2 := by
  obtain ⟨age,lo,hi⟩ := (slotsMem z).mp hz
  rw [one_mul] at hi
  have x : (z.2.toNat : ℤ) = z.2 := Int.toNat_of_nonneg lo
  have flag : (z.2 = 0 ∨ z.2 = size z.1) ↔ z.2.toNat = 0 ∨ z.2.toNat = 2^z.1 := by
    have caster : ((2^z.1:ℕ):ℤ) = size z.1 := by simp [size]
    omega
  have dist : z.1 = 10 → (min z.2.toNat (1024-z.2.toNat) : ℕ) = (GapEdges.dist z.2).toNat := by
    intro e
    rw [e,show size 10 = 1024 by rfl] at hi
    unfold GapEdges.dist
    omega
  have lim : (z.1 = 10 ∧ GapEdges.dist z.2 < 512) ↔
      z.1 = 10 ∧ min z.2.toNat (1024-z.2.toNat) < 512 := by
    by_cases e : z.1 = 10
    · rw [dist e]
      omega
    simp [e]
  simp only [basic,GapEdges.aliasFee,GapEdges.raw,GapEdges.sourcePrice,
    GapEdges.charge,flag,lim,_root_.Uniform2754.SideEval.base]
  split
  · rename_i h
    rw [if_neg (by omega : ¬(z.1 < 10 ∧ (z.2.toNat = 0 ∨ z.2.toNat = 2^z.1))),clipped,←dist h.1]
    constructor
    · dsimp only; positivity
    dsimp only
    push_cast
    field_simp
    ring
  rw [min_eq_left (by norm_num : (0:ℚ) ≤ 1/24),zero_add]
  split
  · rw [edge]
    constructor
    · dsimp only; positivity
    dsimp only
    push_cast
    field_simp
  simp

#print axioms basePrice
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

open _root_.Uniform2754.SideEval

private theorem diffScale (u : Spot) (age : u.1 < 11) (k v : ℕ) :
    max (layerRate u k - (v:ℚ)/2048) 0 * 2048 =
      (((2^(u.1-k)-v : ℕ)) : ℚ) := by
  have e : rateUnits u k = 2^(u.1-k) := by
    unfold rateUnits
    rw [show 11 - min 11 (11+k-u.1) = u.1-k by omega]
  rw [max_mul_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 2048),zero_mul,sub_mul,
    div_mul_cancel₀ _ (by norm_num),rateScale2048,e]
  rcases le_total v (2^(u.1-k)) with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

theorem generatedPrice (L h c y : ℕ)
    (u : Spot) (mem : u ∈ slotsHere 1 11) :
    ∃ v : ℕ, priceAt y L h c u ((v:ℚ)/2048) * 2048 ≤
      (_root_.Uniform2754.SideEval.paid L y u.1 u.2.toNat h 0 c : ℚ) := by
  obtain ⟨age,pos,_⟩ := (slotsMem u).mp mem
  obtain ⟨v,_,bound⟩ := _root_.Uniform2754.SideEval.paidBound L y u.1 u.2.toNat h 0 c
  refine ⟨v,?_⟩
  have lim := (Nat.cast_le (α:=ℚ)).mpr bound
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at lim
  refine le_trans ?_ lim
  rw [priceAt,add_mul,mul_assoc,div_mul_cancel₀ _ (by norm_num),sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
  rw [mul_assoc,diffScale u age]
  simp only [_root_.Uniform2754.SideEval.excess,zero_add,naturalHits L y k u age pos,
    hitsAt,Nat.cast_mul,le_refl]

#print axioms generatedPrice
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
open _root_.Uniform2754.SideEval

private theorem roundUp (n d : ℕ) (pos : 0 < d) : n ≤ d*((n+d-1)/d) := by
  have eq := Nat.mod_add_div (n+d-1) d
  have lt := Nat.mod_lt (n+d-1) pos
  omega

def Quoted (L h c y : ℕ) (b : ℕ → Spot → ℚ) :=
  (∀ i z, 0 ≤ b i z) ∧ ∀ u ∈ slotsHere 1 11, intervals.right u ≤ (y:ℤ) →
    Grouped.ceiling ⟨h,L,y,[]⟩ b c u * 2048 ≤
      (_root_.Uniform2754.SideEval.paid L y u.1 u.2.toNat h 0 c : ℚ)

theorem quoteExists (L h c y : ℕ) (width : (L:ℤ)*size h ≤ 2048) :
    ∃ b, Quoted L h c y b := by
  have ex : ∀ u : Spot, ∃ v : ℕ, u ∈ slotsHere 1 11 →
      priceAt y L h c u ((v:ℚ)/2048) * 2048 ≤
        (_root_.Uniform2754.SideEval.paid L y u.1 u.2.toNat h 0 c : ℚ) := by
    intro u
    by_cases mem : u ∈ slotsHere 1 11
    · obtain ⟨v,lim⟩ := generatedPrice L h c y u mem
      exact ⟨v,fun _ => lim⟩
    exact ⟨0,fun h => (mem h).elim⟩
  choose cut ok using ex
  let b := fun (_ : ℕ) (u : Spot) => (cut u:ℚ)/2048
  have nn (k u) : 0 ≤ b k u := by unfold b; positivity
  refine ⟨b,nn,fun u mem _ => ?_⟩
  rw [ceilingAt L h c y b u (nn c u) ((slotsMem _).mp mem).1 width]
  exact ok u mem

theorem quotedPrices (m L h c p y : ℕ) (hp : 0 < p) (small : y < 2048)
    {b : ℕ → Spot → ℚ} (ht : Quoted L h c y b) :
    Prices (unitFee m ((p:ℚ)/1000) (scalarBonus L h c b ((p:ℚ)/1000) y))
      (_root_.Uniform2754.SideEval.fee m L h c p y) y := by
  intro u mem endLe v
  have id := (indexTile u mem (by omega)).1
  have j := congrArg Prod.fst id
  have x := congrArg Prod.snd id
  simp only [decode] at j x
  simp only [_root_.Uniform2754.SideEval.fee,j,x,unitFee]
  split
  · obtain ⟨pos,eq⟩ := basePrice p u mem
    refine crossBound hp (by decide : 0 < 1000) pos rfl eq (ht.2 u mem endLe) ?_
    unfold Cross
    exact roundUp _ _ (by positivity)
  rw [zero_mul]
  exact Nat.cast_nonneg _

theorem generatedSide (m q L h c p g y scale : ℕ) (hp : 0 < p) (small : y < 2048)
    (pos : 0 < scale) {b : ℕ → Spot → ℚ} (ht : Quoted L h c y b) :
    oneSide m q L h c ((p:ℚ)/1000) b g y ≤
      (_root_.Uniform2754.SideEval.side m L h c p g y scale : ℚ)/scale := by
  have nn := unitNN m (by positivity : (0:ℚ) ≤ (p:ℚ)/1000)
    (scalarBonusOne L h c ht.1 (by positivity : (0:ℚ) ≤ (p:ℚ)/1000) y)
  have bound := generatedBound (g:=g) small pos nn
    (quotedPrices m L h c p y hp small ht) (q+2) 0 0 (Nat.zero_le _)
  simpa only [Nat.cast_zero,zero_sub,oneSide,_root_.Uniform2754.SideEval.side,
    evaluate,valueAt,stateAt,Nat.sub_zero] using bound

#print axioms generatedSide
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward

theorem quoteReplace {L h c y : ℕ} {b d : ℕ → Spot → ℚ} (q : Quoted L h c y b)
    (nn : ∀ i z, 0 ≤ d i z) (same : ∀ z ∈ slotsHere 1 11, intervals.right z ≤ (y:ℤ) →
      d c z = b c z) : Quoted L h c y d := by
  refine ⟨nn,fun z mem lim => ?_⟩
  have bound := q.2 z mem lim
  rw [ceilingByLayer _ _ _ _ _ _ (q.1 c z)] at bound
  rw [ceilingByLayer _ _ _ _ _ _ (nn c z),same z mem lim]
  exact bound

theorem splitQuote (L h c y s : ℕ) (width : (L:ℤ)*size h ≤ 2048)
    (sep : y+s < 2048) :
    ∃ b, Quoted L h c y b ∧ Quoted L h c s (reverseThreshold b) := by
  obtain ⟨l,hl⟩ := quoteExists L h c y width
  obtain ⟨r,hr⟩ := quoteExists L h c s width
  let b := fun i z => if intervals.right z ≤ (y:ℤ) then l i z else r i (reflectSpot z)
  have nn (i z) : 0 ≤ b i z := by
    unfold b
    split
    · exact hl.1 i z
    exact hr.1 i _
  refine ⟨b,quoteReplace hl nn (fun z _ lim => if_pos lim),quoteReplace hr
    (fun i z => nn i (reflectSpot z)) ?_⟩
  intro z mem lim
  have age := ((slotsMem z).mp mem).1
  obtain ⟨_,e,f⟩ := indexTile z mem (by omega)
  have le : _root_.Uniform2754.SideEval.start (endId z) ≤ endId z := Nat.sub_le _ _
  have out : ¬ intervals.right (reflectSpot z) ≤ (y:ℤ) := by
    rw [reflectedRight z age]
    omega
  simp only [reverseThreshold,b,if_neg out,reflect_twice]

#print axioms splitQuote
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
