import Uniform2754ChainPrefixProofPower
import Uniform2754ChainRepairGapClipSingle
import Uniform2754ChainRepairGapClipGrow
import Alias29ContactsPairCode
import Uniform2754ChainPrefixProofSplitPrice
import Uniform2754ChainPrefixProofPanelAvg
import Uniform2754ChainPrefixProofPackedTo
import Uniform2754ChainPrefixProofEndCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


def legal : Run → Bool
  | .dark => true
  | .initial j => decide (j ≤ 4)
  | .joins i j => decide (i < j ∧ j ≤ 4)
  | .visit i | .send i => decide (i < 4)

theorem offeredValid (g : Status) (u b : ℕ) (f : Bits 4) (l : Role)
    (q : Choice) (h : q ∈ offers g u b f l) : q.run.valid := by
  have root : (rootRuns.map Choice.plain).all (fun r => legal r.run) = true := by decide +kernel
  have active : ∀ j : Fin 5, (exits j.val).all (fun r => legal r.run) = true := by decide +kernel
  have special : ∀ i : Fin 4, ∀ a o : Bool,
      (Choice.reserved i.val o a).all (fun r => legal r.run) = true := by decide +kernel
  have ok : (offers g u b f l).all (fun r => legal r.run) = true := by
    cases l with
    | none =>
      rw [offers,Paired.menu]
      split
      · exact root
      exact active ⟨starts u b,by unfold starts;split_ifs <;> decide⟩
    | some x =>
      obtain ⟨i,o⟩ := x
      rw [offers]
      split
      · rfl
      exact special i (f i) o
  have v : legal q.run = true := List.all_eq_true.mp ok q h
  revert v
  cases q.run <;> simp [legal,Run.valid]

open _root_.Alias29.CDF

def shortField (b : Fin 11) (c : ℕ) (g : Status) (p : Option Bool) (t : Quad)
    (R : ℕ) (q : Choice) := mass16 c g p q * oneCount b.val q t * stayNum q R

def shortBooth (b : Fin 11) (c u : ℕ) (f : Bits 4) (l : Role) (g : Status)
    (p : Option Bool) (t : Quad) (R : ℕ) :=
  ((offers g u b.val f l).map (shortField b c g p t R)).sum

theorem shortBoothEq (b : Fin 11) (c u : ℕ) (f : Bits 4) (l : Role) (g : Status)
    (p : Option Bool) (a : Fin (radix b.val)) (x : Masks.Mask) (R : ℕ) :
    Single.single u b.val f l g p c (fun r => stripAt b c r a x * singleStay r R) =
    (shortBooth b c u f l g p (testRank b.val a (fun i => decide (i.val ≤ c) && x i)) R : ℚ)
      / (16 * radix b.val) := by
  let L := offers g u b.val f l
  let T := shortField b c g p (testRank b.val a (fun i => decide (i.val ≤ c) && x i)) R
  have e : (L.map T).sum = ∑ j : Fin L.length, T (L.get j) := by
    have v : (List.ofFn L.get).map T = L.map T := by rw [List.ofFn_get]
    rw [←v,List.map_ofFn,List.sum_ofFn];rfl
  rw [Single.single,shortBooth,e,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro j _
  have ok := offeredValid g u b.val f l _ (L.get_mem j)
  dsimp only [T,L,shortField]
  rw [measured,stripCount _ _ _ _ _ ok,Nat.cast_mul,Nat.cast_mul]
  simp only [stayNum,Nat.cast_ite,Nat.cast_one,singleStay,div_eq_mul_inv,mul_inv]
  ring

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
def shortTerm (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask)
    (f : Bits 4) (t : Quad) (R : ℕ) :=
  fees p m *
    (shortBooth b c u f none .centered none t R ^ k *
     (∏ a, shortBooth b c u f none .pending (some a) t R ^ room (Paired.hue (m:=m)) p a) *
     ∏ y : ↥m × Bool, shortBooth b c u f (some (y.1.val,y.2)) .pending (some (Paired.hue y)) t R)

def testShort (b : Fin 11) (c : ℕ) (a : Fin (radix b.val)) (x : Masks.Mask) :=
  testRank b.val a (fun i => decide (i.val ≤ c) && x i)

theorem shortTermEq (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask)
    (f : Bits 4) (a : Fin (radix b.val)) (x : Masks.Mask) (R : ℕ) :
    tallyProduct u b.val 0 k p m f c (fun r => stripAt b c r a x * singleStay r R) =
      (shortTerm b c u k p m f (testShort b c a x) R : ℚ) /
        (16 * radix b.val : ℚ)^populationSize k p := by
  by_cases h : fees p m = 0
  · rw [shortTerm,h,tallyProduct]
    unfold fees at h
    rw [h];simp
  rw [← slots k p m h]
  simp only [tallyProduct,stripeProduct,Nat.zero_sub,pow_zero,mul_one,shortBoothEq,
    shortTerm,testShort,div_pow,prod_div_distrib,prod_pow_eq_pow_sum,prod_const,
    card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,fees,Nat.cast_mul,
    Nat.cast_prod,Nat.cast_pow,pow_add]
  rw [Nat.mul_comm m.card 2]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


def codePartial (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (d m : Mask) (R : ℕ) : ℤ :=
  ∑ z : Bits 4, ∑ a : Fin (radix b.val), ∑ x : Masks.Mask,
    orientInt (fixedMask c d) x *
      ((if m.Nonempty then 1 else 4 : ℤ) *
        shortTerm b c u k p m (stencil b.val z) (testShort b c a x) R)

theorem profileInt (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (d m : Mask) (R : ℕ) :
    profile b c u k d m R p =
    (codePartial b c u k p d m R:ℚ) / denominator b.val (populationSize k p) := by
  simp only [profile,atPoint,avg,Fintype.card_fin,show Fintype.card (Bits 4)=16 by simp [Bits],
    shortTermEq,codePartial,Int.cast_sum,Int.cast_mul,Int.cast_natCast,intEq,sum_div,
    denominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro x _
  by_cases h : m.Nonempty <;> simp only [discount,h,↓reduceIte,Int.cast_one,Int.cast_ofNat,
    div_eq_mul_inv,mul_inv] <;> ring

def panelPartial (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ) (flag : Bool)
    (R : ℕ) : ℤ :=
  ∑ d : Mask, if byFlag i d = flag ∧ fits c d then
    codePartial b c u k p d (needMask i d) R else 0

theorem panelPartialEq (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ) (flag : Bool)
    (R : ℕ) :
    splitFactors b c u k i p flag R =
    (panelPartial b c u k i p flag R:ℚ) / denominator b.val (populationSize k p) := by
  rw [splitFactors,panelPartial,Int.cast_sum,sum_div]
  apply sum_congr rfl
  intro d _
  by_cases h : byFlag i d = flag <;> by_cases ht : fits c d <;>
    simp [h,ht,Masks.ind,profileInt]

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF PackedTo

theorem boothDegree (b : Fin 11) (c u : ℕ) (f : Bits 4) (l : Role) (g : Status)
    (p : Option Bool) (t : Quad) : PackedTo 1 (shortBooth b c u f l g p t) := by
  let L := offers g u b.val f l
  let F (j : Fin L.length) (X : ℕ) := shortField b c g p t X (L.get j)
  have e : shortBooth b c u f l g p t = fun x => ∑ j, F j x := by
    funext x
    have v : (List.ofFn L.get).map (shortField b c g p t x) = L.map (shortField b c g p t x) :=
      by rw [List.ofFn_get]
    rw [shortBooth,←v,List.map_ofFn,List.sum_ofFn];rfl
  rw [e]
  apply addUp
  intro j
  unfold F shortField stayNum
  split
  · simpa using atom (mass16 c g p (L.get j) * oneCount b.val (L.get j) t) 1 le_rfl
  exact PackedTo.const _ _

theorem shortDegreeBound (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask)
    (f : Bits 4) (t : Quad) :
    PackedTo (populationSize k p) (shortTerm b c u k p m f t) := by
  by_cases h : fees p m = 0
  · have e : shortTerm b c u k p m f t = fun _ => 0 := by funext x;simp [shortTerm,h]
    rw [e]; exact PackedTo.const _ _
  let B := shortBooth b c u f
  let r := room (Paired.hue (m:=m)) p
  have hp := PackedTo.factors univ (fun a => fun X => B none .pending (some a) t X ^ r a)
    (fun a => 1*r a) (fun a => (boothDegree ..).power _)
  have hq := PackedTo.factors univ
    (fun y : ↥m × Bool => B (some (y.1.val,y.2)) .pending (some (Paired.hue y)) t)
    (fun _ => 1) (fun _ => boothDegree ..)
  have ht := (PackedTo.const (fees p m) 0).mul
    ((((boothDegree b c u f none .centered none t).power k).mul hp).mul hq)
  simp only [one_mul,zero_add,sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_bool,smul_eq_mul,mul_one,Nat.mul_comm m.card 2] at ht
  rw [←slots k p m h]
  exact ht

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open PackedTo

def sideWeight (neg : Bool) (a : ℤ) := if neg then (-a).toNat else a.toNat

def unsigned (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (flag neg : Bool) (R : ℕ) : ℕ :=
  ∑ d : Mask, if byFlag i d = flag ∧ fits c d then
    ∑ z : Bits 4, ∑ a : Fin (radix b.val), ∑ x : Masks.Mask,
      sideWeight neg (orientInt (fixedMask c d) x) *
      ((if (needMask i d).Nonempty then 1 else 4) *
        shortTerm b c u k p (needMask i d) (stencil b.val z) (testShort b c a x) R)
    else 0

theorem unsignedDiff (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (flag : Bool) (R : ℕ) :
    panelPartial b c u k i p flag R =
    (unsigned b c u k i p flag false R:ℤ) - unsigned b c u k i p flag true R := by
  have h (a : ℤ) : a = (sideWeight false a:ℤ) - sideWeight true a := by
    simp only [sideWeight,Bool.false_eq_true,↓reduceIte];omega
  simp only [panelPartial,unsigned,codePartial,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  split
  · simp only [←sum_sub_distrib,←sub_mul,←h]
  simp

theorem unsignedDegree (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (flag neg : Bool) :
    PackedTo (populationSize k p) (unsigned b c u k i p flag neg) := by
  unfold unsigned
  apply addUp
  intro d
  by_cases he : byFlag i d = flag ∧ fits c d
  · simp only [he,↓reduceIte]
    apply addUp
    intro z
    apply addUp
    intro a
    apply addUp
    intro x
    have h := shortDegreeBound b c u k p (needMask i d) (stencil b.val z) (testShort b c a x)
    simpa only [zero_add] using
      (PackedTo.const (sideWeight neg (orientInt (fixedMask c d) x)) 0).mul
        ((PackedTo.const (if (needMask i d).Nonempty then 1 else 4) 0).mul h)
  simp only [he,↓reduceIte]
  exact PackedTo.const _ _

end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
