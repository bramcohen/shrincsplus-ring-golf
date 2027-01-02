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

private theorem valid_5 {f : ℕ → Bool} {a : ℕ}
    (h0 : slice f a 80 = true) (h1 : slice f (a+80) 80 = true)
    (h2 : slice f (a+160) 80 = true) (h3 : slice f (a+240) 80 = true)
    (h4 : slice f (a+320) 80 = true) : Valid f a (a+400) := by
  have v0 := sliceValid h0
  have v1 : Valid f (a+80) (a+160) := by simpa [Nat.add_assoc] using sliceValid h1
  have v2 : Valid f (a+160) (a+240) := by simpa [Nat.add_assoc] using sliceValid h2
  have v3 : Valid f (a+240) (a+320) := by simpa [Nat.add_assoc] using sliceValid h3
  have v4 : Valid f (a+320) (a+400) := by simpa [Nat.add_assoc] using sliceValid h4
  exact Valid.next (Valid.next (Valid.next (Valid.next v0 v1) v2) v3) v4

theorem Bucket.good_of_4 {p : Bucket} {u : ℕ} {b : Fin 11} {n : ℕ} {x : Fin 16}
    (hr : radix b.val = 255)
    (h0 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 0 80 = true)
    (h1 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 80 80 = true)
    (h2 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 160 80 = true)
    (h3 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 240 15 = true)
    (hc : spectrum p.bins 255 = p.freq) :
    p.Good u b n x :=
  ⟨by apply Valid.done; rw [hr, ←fastRankEq]; exact Valid.next (Valid.next (Valid.next (sliceValid h0) (sliceValid h1)) (sliceValid h2)) (sliceValid h3),
   by rw [hr]; exact hc⟩

theorem Bucket.good_of_19 {p : Bucket} {u : ℕ} {b : Fin 11} {n : ℕ} {x : Fin 16}
    (hr : radix b.val = 1445)
    (h0 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 0 80 = true)
    (h1 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 80 80 = true)
    (h2 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 160 80 = true)
    (h3 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 240 80 = true)
    (h4 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 320 80 = true)
    (h5 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 400 80 = true)
    (h6 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 480 80 = true)
    (h7 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 560 80 = true)
    (h8 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 640 80 = true)
    (h9 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 720 80 = true)
    (h10 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 800 80 = true)
    (h11 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 880 80 = true)
    (h12 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 960 80 = true)
    (h13 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1040 80 = true)
    (h14 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1120 80 = true)
    (h15 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1200 80 = true)
    (h16 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1280 80 = true)
    (h17 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1360 80 = true)
    (h18 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1440 5 = true)
    (hc : spectrum p.bins 1445 = p.freq) :
    p.Good u b n x :=
  ⟨by
    apply Valid.done; rw [hr, ←fastRankEq]
    exact Valid.next (Valid.next (Valid.next (Valid.next (Valid.next (Valid.next
      (valid_5 h0 h1 h2 h3 h4) (valid_5 h5 h6 h7 h8 h9)) (valid_5 h10 h11 h12 h13 h14))
      (sliceValid h15)) (sliceValid h16)) (sliceValid h17)) (sliceValid h18),
   by rw [hr]; exact hc⟩

theorem Bucket.good_of_26 {p : Bucket} {u : ℕ} {b : Fin 11} {n : ℕ} {x : Fin 16}
    (hr : radix b.val = 2025)
    (h0 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 0 80 = true)
    (h1 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 80 80 = true)
    (h2 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 160 80 = true)
    (h3 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 240 80 = true)
    (h4 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 320 80 = true)
    (h5 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 400 80 = true)
    (h6 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 480 80 = true)
    (h7 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 560 80 = true)
    (h8 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 640 80 = true)
    (h9 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 720 80 = true)
    (h10 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 800 80 = true)
    (h11 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 880 80 = true)
    (h12 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 960 80 = true)
    (h13 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1040 80 = true)
    (h14 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1120 80 = true)
    (h15 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1200 80 = true)
    (h16 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1280 80 = true)
    (h17 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1360 80 = true)
    (h18 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1440 80 = true)
    (h19 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1520 80 = true)
    (h20 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1600 80 = true)
    (h21 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1680 80 = true)
    (h22 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1760 80 = true)
    (h23 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1840 80 = true)
    (h24 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 1920 80 = true)
    (h25 : slice (fastRank u b n (maskFlags x) p.bins p.rows p.size) 2000 25 = true)
    (hc : spectrum p.bins 2025 = p.freq) :
    p.Good u b n x :=
  ⟨by
    apply Valid.done; rw [hr, ←fastRankEq]
    exact Valid.next (Valid.next (Valid.next (Valid.next (Valid.next
      (valid_5 h0 h1 h2 h3 h4) (valid_5 h5 h6 h7 h8 h9)) (valid_5 h10 h11 h12 h13 h14))
      (valid_5 h15 h16 h17 h18 h19)) (valid_5 h20 h21 h22 h23 h24)) (sliceValid h25),
   by rw [hr]; exact hc⟩

