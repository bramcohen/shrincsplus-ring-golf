import Uniform2754ChainRimSigned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack







structure Bucket where
  size : ℕ
  bins : ℕ
  rows : ℕ
  freq : ℕ

def Bucket.Good (p : Bucket) (u : ℕ) (b : Fin 11) (n : ℕ) (x : Fin 16) :=
  checkRows u b n (maskFlags x) p.bins p.rows p.size = true ∧
  spectrum p.bins (radix b.val) = p.freq

def Bucket.read (p : Bucket) (short : Bool) (q : ℕ) :=
  if short then shortTotal p.size p.rows p.freq q else totalRows p.size p.rows p.freq q

theorem Bucket.limb (p : Bucket) {u : ℕ} {b : Fin 11} {n : ℕ} {x : Fin 16}
    (ok : p.Good u b n x) (hn : (b.val < 8 ∧ (n=0 ∨ n=2)) ∨ n=1)
    {q j k l t : ℕ} (hq : q≤28) (h : k+l+t=q) (hj : j≤q)
    (short : Bool) (hs : short=true → t=0) :
    wordLimb (p.read short q) (j+cell q l t) =
      wordLimb ((profiles u b n (maskFlags x) hn).packed q) (j+cell q l t) := by
  rw [Bucket.read,←ok.2,wordEq,wordEq]
  cases short
  · exact congrArg (fun z => _root_.Uniform2754.Small.Packed.limb
      _root_.Uniform2754.ChainRimPack.scale z (j+cell q l t))
        (certifiedRows u b n _ hn _ _ _ ok.1 q).symm
  have a := hs rfl
  subst t
  exact shortPacked _ _ _ _ hn _ _ _ ok.1 q j k l hq h hj

abbrev Catalogue := Fin 16 → Bucket
def Listed (L : Catalogue) (u : ℕ) (b : Fin 11) (n : ℕ) := ∀ x, (L x).Good u b n x

def numerator (L : Catalogue) (short : Bool) (q l t j : ℕ) (m : Fin 16) :=
  signedAt (fun x => (L x).read short q) m (j+cell q l t)

theorem Listed.exact {L : Catalogue} {u : ℕ} {b : Fin 11} {n : ℕ}
    (all : Listed L u b n) (hn : (b.val < 8 ∧ (n=0 ∨ n=2)) ∨ n=1)
    {q j k l t : ℕ} (hq : q≤28) (h : k+l+t=q) (hj : j≤q)
    (short : Bool) (hs : short=true → t=0) (m : Fin 16) :
    (numerator L short q l t j m:ℚ) =
      unitScale b.val q l t * axis u b (masked m) n k l t j :=
  signedAtEq u b n (fun x => profiles u b n x hn) _ m _ _ _ _ _ hq h hj
     (fun x => (L x).limb (all x) hn hq h hj short hs)

def upwards (z : ℤ) (d unit : ℕ) := (z.toNat * unit + (d-1))/d

theorem upwards_fits (z : ℤ) {d : ℕ} (hd : 0 < d) (unit : ℕ) :
    fits z d unit (upwards z d unit) := by
  apply decide_eq_true
  have a := Nat.div_add_mod (z.toNat * unit + (d-1)) d
  have e := Nat.mod_lt (z.toNat * unit + (d-1)) hd
  have l : z.toNat * unit ≤ d * upwards z d unit := by unfold upwards; omega
  exact le_trans (mul_le_mul_of_nonneg_right (show z ≤ (z.toNat:ℤ) by omega) (Int.natCast_nonneg unit))
    (by exact_mod_cast l)

def splitPrice (a b : Catalogue) (short : Bool) (w unit q l t j : ℕ)
    (m : Fin 16) (z : Bool) :=
  upwards (lane (numerator a short q l t j m) (numerator b short q l t j m) z)
    (laneScale (unitScale w q l t) z) unit

def finalCost (a : Catalogue) (w unit q l t j : ℕ) (m : Fin 16) :=
  upwards (numerator a false q l t j m) (unitScale w q l t) unit

theorem splitPrice_ok {a b : Catalogue} {u : ℕ} {w : Fin 11}
    (A : Listed a u w 0) (B : Listed b u w 2) (hw : w.val<8)
    {unit k l t j : ℕ} (hu : 0 < unit) (hq : k+l+t ≤ 28) (hj : j≤k+l+t)
    (short : Bool) (hs : short=true → t=0) (m : Fin 16) (z : Bool) :
    max 0 (splitTag u w (masked m) k l t j z) ≤
      splitPrice a b short w.val unit (k+l+t) l t j m z / (unit:ℚ) := by
  refine tagValid (A.exact (Or.inl ⟨hw,Or.inl rfl⟩) hq rfl hj short hs m)
    (B.exact (Or.inl ⟨hw,Or.inr rfl⟩) hq rfl hj short hs m)
    hu z (upwards_fits _ ?_ unit)
  have h := unitPos w.val (k+l+t) l t (by omega)
  cases z <;> simp [laneScale,h]

theorem finalCost_ok {a : Catalogue} {u : ℕ} {w : Fin 11}
    (A : Listed a u w 1) {unit k l t j : ℕ} (hu : 0 < unit)
    (hq : k+l+t ≤ 28) (hj : j≤k+l+t) (m : Fin 16) :
    max 0 (plain u w (masked m) k l t j) ≤
      finalCost a w.val unit (k+l+t) l t j m / (unit:ℚ) := by
  have h := unitPos w.val (k+l+t) l t (by omega)
  exact boundedSigned (A.exact (Or.inr rfl) hq rfl hj false (by simp) m)
    h hu (upwards_fits _ h unit)

