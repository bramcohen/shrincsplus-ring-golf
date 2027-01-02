import Uniform2752LargeSweepIncoming
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Prod
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
/-- Undo a nonnegative displacement before looking up a residue. -/
def rewind (z shift : ℕ) := (z + (2049 - shift % 2049)) % 2049

theorem rewind_eq {z shift a : ℕ} (h : z % 2049 = (a + shift) % 2049) :
    rewind z shift = a % 2049 := by
  have k : shift % 2049 < 2049 := Nat.mod_lt _ (by decide)
  rw [rewind,Nat.add_mod,h,← Nat.add_mod,add_assoc]
  have step : (shift + (2049 - shift % 2049)) % 2049 = 0 := by
    rw [Nat.add_mod,← Nat.add_mod_mod]
    omega
  rw [Nat.add_mod,step,add_zero,Nat.mod_mod]

def suffixCell (J : ℕ → ℕ → ℚ) (k b z : ℕ) :=
  J (k+10) (rewind (512*b+z) (if b < 2^k then 3*2^(k+8) else 0))

def suffixStart (J : ℕ → ℕ → ℚ) (guard : Bool) (z : ℕ) :=
  if guard then max (J 9 z) (J 9 (rewind z 384)) else 0

/-- k counts ordinary rows through lag k+9. Each step removes
one oldest bit before reading the shorter suffix. -/
def suffixTable (J : ℕ → ℕ → ℚ) (guard : Bool) (z : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => suffixStart J guard z
  | k+1, b => suffixTable J guard z k (b % 2^k) + suffixCell J k b z

theorem suffix_unroll (J : ℕ → ℕ → ℚ) (guard : Bool) (z k b : ℕ) :
    suffixTable J guard z k (b % 2^k) =
      suffixStart J guard z + ∑ i ∈ range k, suffixCell J i (b % 2^(i+1)) z := by
  induction k with
  | zero => simp [suffixTable]
  | succ k ih =>
    rw [suffixTable,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ k)),ih,
      sum_range_succ,add_assoc]

theorem suffix_upper (J : ℕ → ℕ → ℚ) (guard : Bool) (z k b : ℕ) (initial M : ℚ)
    (cost : ℕ → ℚ) (first : initial ≤ suffixStart J guard z)
    (each : ∀ i < k, cost i ≤ suffixCell J i (b % 2^(i+1)) z)
    (table : ∀ j < 2^k, suffixTable J guard z k j ≤ M) :
    initial + ∑ i ∈ range k, cost i ≤ M := by
  have bound := table (b % 2^k) (Nat.mod_lt b (by positivity))
  rw [suffix_unroll] at bound
  exact (add_le_add first (sum_le_sum fun i hi => each i (mem_range.mp hi))).trans bound
end
noncomputable section
set_option autoImplicit false
open Finset
/-- The interval of successors for a short marker after undoing
the outer-child displacement. -/
def onStrip (z l x : ℕ) : Prop :=
  ∃ j < 2^l, (z + 2^(l-1)) % 2049 = (x * 2^l + j) % 2049

theorem strip_hit {base common src dst x z shift m : ℕ}
    (hs : src % 2049 = (base + 1024 + x) % 2049)
    (hb : (base * 2^(m+1)) % 2049 = (common + shift) % 2049)
    (hd : dst % 2049 = (common + z) % 2049)
    (hit : (fiber src (m+1) dst).Nonempty) :
    onStrip (rewind z shift) (m+1) x := by
  obtain ⟨b,h⟩ := hit
  have edge := (mem_filter.mp h).2
  unfold endpoint at edge
  have eq : (src * 2^(m+1) + encode (m+1) b) % 2049 =
      ((base+1024+x) * 2^(m+1) + encode (m+1) b) % 2049 := by
    rw [Nat.add_mod,Nat.mul_mod,hs,← Nat.mul_mod,← Nat.add_mod]
  rw [eq] at edge
  have step : ((base+1024+x) * 2^(m+1) + encode (m+1) b + 2^m) =
      base * 2^(m+1) + (x * 2^(m+1) + encode (m+1) b) + 2049 * 2^m := by
    rw [pow_succ]
    ring
  let a := x * 2^(m+1) + encode (m+1) b
  have same : (common + (a+shift)) % 2049 = (common + (z+2^m)) % 2049 := by
    rw [← add_assoc,add_right_comm common a,← add_assoc common z,Nat.add_mod,← hb,← Nat.add_mod]
    unfold a
    rw [← Nat.add_mul_mod_self_left _ 2049 (2^m),← step]
    have alt := congrArg (fun v => v % 2049) edge
    simp only [Nat.mod_mod,hd] at alt
    rw [Nat.add_mod,alt,← Nat.add_mod]
  have cut : a+shift ≡ z+2^m [MOD 2049] := Nat.ModEq.add_left_cancel' common same
  refine ⟨encode (m+1) b,small _ _,?_⟩
  rw [Nat.succ_sub_one]
  change (rewind z shift + 2^m) % 2049 = a % 2049
  rw [← rewind_eq cut.symm]
  unfold rewind
  rw [Nat.mod_add_mod,add_right_comm]

theorem Leg.strip {d : Leg} {base common x z shift : ℕ}
    (hs : d.src % 2049 = (base+1024+x) % 2049)
    (hb : (base * 2^d.lag) % 2049 = (common + shift) % 2049)
    (hd : d.dst % 2049 = (common + z) % 2049)
    (h : d.delta ≠ 0) : onStrip (rewind z shift) d.lag x := by
  have live := (d.support h).1
  have hit : (fiber d.src d.lag d.dst).Nonempty := (d.support h).2.2
  obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show d.lag ≠ 0 by unfold lag; omega)
  rw [eq] at hb hit ⊢
  exact strip_hit hs hb hd hit
variable {X : Type}
open scoped Classical

/-- Each cell indexes a contact lag and a horizontal marker coordinate.
The age is the root lag n minus the contact lag and two initial turns. -/
def markerGrid (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 10 ×ˢ Icc 0 128).filter (fun p =>
    p.1+2 ≤ n ∧ n ≤ p.1+9 ∧ p.2 ≤ 2^(n-p.1-2))

def markerJ (A : ℕ → ℕ → ℚ) (n z : ℕ) :=
  ∑ p ∈ markerGrid n, if onStrip z p.1 p.2 then
    A (n-p.1-2) p.2 * lagCharge p.1 else 0

theorem marker_sum (S : Finset X) (d : X → Leg) (x : X → ℕ)
    (n z : ℕ) (A : ℕ → ℕ → ℚ) (pos : ∀ i j, 0 ≤ A i j)
    (age : ∀ y ∈ S, (d y).delta ≠ 0 →
      (d y).lag+2 ≤ n ∧ n ≤ (d y).lag+9 ∧ x y ≤ 2^(n-(d y).lag-2))
    (inside : ∀ y ∈ S, (d y).delta ≠ 0 → onStrip z (d y).lag (x y))
    (one : ∀ y ∈ S, ∀ w ∈ S, (d y).delta ≠ 0 → (d w).delta ≠ 0 →
      (d y).lag = (d w).lag → x y = x w → y = w) :
    ∑ y ∈ S, A (n-(d y).lag-2) (x y) * (d y).delta ≤ markerJ A n z := by
  let F := S.filter (fun y => (d y).delta ≠ 0)
  let f := fun y => ((d y).lag,x y)
  let g := fun p : ℕ × ℕ =>
    if onStrip z p.1 p.2 then A (n-p.1-2) p.2 * lagCharge p.1 else 0
  have inj : Set.InjOn f (↑F) := by
    intro y hy w hw eq
    obtain ⟨a,b⟩ := mem_filter.mp hy
    obtain ⟨c,e⟩ := mem_filter.mp hw
    exact one y a w c b e (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  have sub : F.image f ⊆ markerGrid n := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    obtain ⟨a,b⟩ := mem_filter.mp hy
    have h := age y a b
    have lo := ((d y).support b).1
    have hi := ((d y).support b).2.1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ⟨Nat.zero_le _,?_⟩⟩,h⟩
    · simp only [f,Leg.lag]; omega
    · exact h.2.2.trans (Nat.pow_le_pow_right (by decide) (show n-(d y).lag-2 ≤ 7 by omega))
  calc
    _ = ∑ y ∈ F, A (n-(d y).lag-2) (x y) * (d y).delta := by
      symm
      refine sum_subset (filter_subset _ _) fun y hy hn => ?_
      have hz : (d y).delta = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hy,h⟩)
      rw [hz,mul_zero]
    _ = ∑ p ∈ F.image f, g p := by
      rw [sum_image inj]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨a,b⟩ := mem_filter.mp hy
      simp only [g,f,if_pos (inside y a b),(d y).exact_charge b]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg sub fun p _ _ => ?_
      unfold g
      split
      · exact mul_nonneg (pos _ _) (by unfold lagCharge; positivity)
      · exact le_rfl
end
noncomputable section
set_option autoImplicit false
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Contacts

/-- The integer code of the n directions starting at turn t. -/
def bitWord (p : Path) (t n : ℕ) := encode n (read p t n)

theorem bitWord_succ (p : Path) (t n : ℕ) :
    bitWord p t (n+1) = 2 * bitWord p t n + (p.dir (t+n)).toNat := rfl

theorem bitWord_append (p : Path) (t n m : ℕ) :
    bitWord p t (n+m) = bitWord p t n * 2^m + bitWord p (t+n) m := by
  induction m with
  | zero => simp [show bitWord p (t+n) 0 = 0 from rfl]
  | succ m ih =>
    rw [← Nat.add_assoc,bitWord_succ,ih,bitWord_succ,pow_succ,Nat.add_assoc t n m]
    ring

theorem bitWord_suffix (p : Path) (t k i : ℕ) (hi : i ≤ k) :
    bitWord p t k % 2^i = bitWord p (t+(k-i)) i := by
  have h := bitWord_append p t (k-i) i
  rw [Nat.sub_add_cancel hi] at h
  rw [h,Nat.mul_comm (bitWord _ _ _),Nat.add_comm,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (small _ _)

theorem bitWord_high (p : Path) (t i : ℕ) :
    bitWord p t (i+1) < 2^i ↔ p.dir t = false := by
  have h := bitWord_append p t 1 i
  rw [Nat.add_comm 1 i] at h
  have first : bitWord p t 1 = (p.dir t).toNat := by
    rw [bitWord_succ]
    simp [show bitWord p t 0 = 0 from rfl]
  have lo : bitWord p (t+1) i < 2^i := small _ _
  rw [h,first]
  cases p.dir t <;> simp <;> omega

theorem aligned_target (p : Path) (t k i z dst : ℕ) (hi : i+1 ≤ k)
    (dest : dst % 2049 = ((p.site (t+k)).val * 512 + z) % 2049) :
    dst % 2049 =
      ((p.site (t+(k-(i+1)))).val * 2^(i+10) +
        (512 * (bitWord p t k % 2^(i+1)) + z)) % 2049 := by
  rw [dest,bitWord_suffix p t k _ hi]
  let a := t+(k-(i+1))
  have h : (p.site (t+k)).val =
      ((p.site a).val * 2^(i+1) + bitWord p a (i+1)) % 2049 := by
    have e : a+(i+1) = t+k := by unfold a; omega
    exact e ▸ position p a (i+1)
  rw [h,Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]
  change _ = ((p.site a).val * 2^(i+10) + (512 * bitWord p a (i+1) + z)) % 2049
  rw [show i+10=i+1+9 by omega,pow_add]
  congr 1
  ring
def outerShift (p : Path) (a n : ℕ) :=
  if p.dir a = false then 3*2^(n-2) else 0

/-- The root's local relation before substituting the low bits of
the common suffix. -/
def framedSource (p : Path) (a n x : ℕ) (d : Leg) : Prop :=
  ∃ base, d.src % 2049 = (base+1024+x) % 2049 ∧
    (base*2^d.lag) % 2049 = ((p.site a).val*2^n + outerShift p a n) % 2049

theorem aligned_strip (p : Path) (t k i z x : ℕ) (d : Leg) (hi : i+1 ≤ k)
    (dest : d.dst % 2049 = ((p.site (t+k)).val * 512 + z) % 2049)
    (src : framedSource p (t+(k-(i+1))) (i+10) x d) (ne : d.delta ≠ 0) :
    onStrip (rewind (512 * (bitWord p t k % 2^(i+1)) + z)
      (if bitWord p t k % 2^(i+1) < 2^i then 3*2^(i+8) else 0)) d.lag x := by
  obtain ⟨base,hsrc,hbase⟩ := src
  have h := d.strip hsrc hbase (aligned_target p t k i z d.dst hi dest) ne
  have high : bitWord p t k % 2^(i+1) < 2^i ↔ p.dir (t+(k-(i+1))) = false := by
    rw [bitWord_suffix p t k _ hi,bitWord_high]
  rw [if_congr high rfl rfl]
  exact h
end
noncomputable section
set_option autoImplicit false
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Contacts

variable {X : Type}

/-- One row of the incoming table. A is the vector of prices of
this source root, indexed by age and position. -/
structure MarkerRow (X : Type) where
  S : Finset X
  d : X → Leg
  x : X → ℕ
  A : ℕ → ℕ → ℚ
  pos : ∀ i j, 0 ≤ A i j
  one : ∀ y ∈ S, ∀ w ∈ S, (d y).delta ≠ 0 → (d w).delta ≠ 0 →
    (d y).lag = (d w).lag → x y = x w → y = w

def MarkerRow.aligned (v : MarkerRow X) (p : Path) (a n z : ℕ) : Prop :=
  ∀ y ∈ v.S, (v.d y).delta ≠ 0 →
    ((v.d y).lag+2 ≤ n ∧ n ≤ (v.d y).lag+9 ∧ v.x y ≤ 2^(n-(v.d y).lag-2)) ∧
    framedSource p a n (v.x y) (v.d y) ∧
    (v.d y).dst % 2049 = ((p.site (a+(n-9))).val * 512 + z) % 2049

def MarkerRow.cost (v : MarkerRow X) (n : ℕ) :=
  ∑ y ∈ v.S, v.A (n-(v.d y).lag-2) (v.x y) * (v.d y).delta

def rowsJ (w : ℕ → MarkerRow X) (n : ℕ) := markerJ (w n).A n

theorem price_suffix_row (w : ℕ → MarkerRow X) (p : Path) (t k i z : ℕ)
    (hi : i < k) (frame : (w (i+10)).aligned p (t+(k-(i+1))) (i+10) z) :
    (w (i+10)).cost (i+10) ≤ suffixCell (rowsJ w) i (bitWord p t k % 2^(i+1)) z := by
  let v := w (i+10)
  refine marker_sum v.S v.d v.x (i+10) _ v.A v.pos
    (fun y hy h => (frame y hy h).1) ?_ v.one
  intro y hy h
  obtain ⟨_,src,dest⟩ := frame y hy h
  rw [show t+(k-(i+1))+(i+10-9)=t+k by omega] at dest
  exact aligned_strip p t k i z _ _ hi dest src h

theorem price_nine (w : ℕ → MarkerRow X) (p : Path) (a z : ℕ)
    (hz : z < 2049) (frame : (w 9).aligned p a 9 z) :
    (w 9).cost 9 ≤ suffixStart (rowsJ w) true z := by
  let v := w 9
  have bound : v.cost 9 ≤ rowsJ w 9 (rewind z (outerShift p a 9)) := by
    refine marker_sum v.S v.d v.x 9 _ v.A v.pos
      (fun y hy h => (frame y hy h).1) ?_ v.one
    intro y hy h
    obtain ⟨_,⟨base,hs,hb⟩,hd⟩ := frame y hy h
    exact (v.d y).strip hs hb hd h
  apply bound.trans
  simp only [suffixStart,if_true,outerShift]
  split
  · exact le_max_right _ _
  · rw [show rewind z 0 = z by simp [rewind,Nat.mod_eq_of_lt hz]]
    exact le_max_left _ _

theorem price_rows (w : ℕ → MarkerRow X) (p : Path) (t k z : ℕ)
    (guard : Bool) (M : ℚ) (hz : z < 2049)
    (nine : guard = true → (w 9).aligned p (t+k) 9 z)
    (frames : ∀ i < k, (w (i+10)).aligned p (t+(k-(i+1))) (i+10) z)
    (table : ∀ j < 2^k, suffixTable (rowsJ w) guard z k j ≤ M) :
    (if guard then (w 9).cost 9 else 0) +
      ∑ i ∈ range k, (w (i+10)).cost (i+10) ≤ M := by
  refine suffix_upper (rowsJ w) guard z k (bitWord p t k) _ M
    (fun i => (w (i+10)).cost (i+10)) ?_ (fun i hi => price_suffix_row w p t k i z hi
      (frames i hi)) table
  cases guard
  · exact le_rfl
  · exact price_nine w p (t+k) z hz (nine rfl)
end
noncomputable section
set_option autoImplicit false
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Contacts

/-- The outer child after two turns away from the target. -/
def outerChild (p : Path) (t : ℕ) : ℕ :=
  (4*(p.site t).val + if p.dir t = false then 3 else 0) % 2049

def markerSite (p : Path) (t i x : ℕ) :=
  (outerChild p t * 2^i + 1024 + x) % 2049

theorem outer_evolve (p : Path) (t i l : ℕ) :
    (outerChild p t * 2^i * 2^l) % 2049 =
      ((p.site t).val * 2^(i+2+l) + outerShift p t (i+2+l)) % 2049 := by
  rw [mul_assoc,outerChild,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,outerShift,
    show i+2+l-2=i+l by omega,pow_add,pow_add]
  split <;> congr 1 <;> ring

theorem marker_frame (p : Path) (t i n x : ℕ) (d : Leg)
    (src : d.src = markerSite p t i x) (finish : d.finish = t+2+i)
    (start : d.start = t+n) (live : d.live) :
    framedSource p t n x d := by
  have age : i+2+d.lag = n := by unfold Leg.live at live; unfold Leg.lag; omega
  refine ⟨outerChild p t * 2^i,?_,?_⟩
  · rw [src,markerSite,Nat.mod_mod]
  · simpa only [age] using outer_evolve p t i d.lag

theorem marker_age (i n t : ℕ) (d : Leg)
    (finish : d.finish = t+2+i) (start : d.start = t+n)
    (age : i ≤ 7) (ne : d.delta ≠ 0) :
    d.lag+2 ≤ n ∧ n ≤ d.lag+9 ∧ n-d.lag-2 = i ∧ n ≤ 19 := by
  obtain ⟨lo,hi,_⟩ := d.support ne
  unfold Leg.lag
  omega
def markerLeg (p : Path) (a n dst : ℕ) (y : ℕ × ℕ) : Leg :=
  ⟨a+2+y.1,a+n,markerSite p a y.1 y.2,dst⟩

def markerSites : Finset (ℕ × ℕ) :=
  (Icc 0 7 ×ˢ Icc 0 128).filter (fun y => y.2 ≤ 2^y.1)

/-- All possible short markers, including the endpoints that may
be dropped from the physical cover. -/
def physicalRow (p : Path) (a n dst : ℕ)
    (A : ℕ → ℕ → ℚ) (pos : ∀ i x, 0 ≤ A i x) : MarkerRow (ℕ × ℕ) where
  S := markerSites
  d := markerLeg p a n dst
  x := Prod.snd
  A := A
  pos := pos
  one := by
    intro y _ w _ hy hw lag eq
    have l := ((markerLeg p a n dst y).support hy).1
    have r := ((markerLeg p a n dst w).support hw).1
    simp only [markerLeg,Leg.lag] at lag l r
    exact Prod.ext (by omega) eq

theorem physical_aligned (p : Path) (a n dst z : ℕ)
    (dest : dst % 2049 = ((p.site (a+(n-9))).val * 512 + z) % 2049)
    (A : ℕ → ℕ → ℚ) (pos : ∀ i x, 0 ≤ A i x) :
    (physicalRow p a n dst A pos).aligned p a n z := by
  intro y hy h
  have mem : y ∈ markerSites := hy
  obtain ⟨inGrid,small⟩ := mem_filter.mp mem
  have age := (mem_Icc.mp (mem_product.mp inGrid).1).2
  let d := markerLeg p a n dst y
  have ne : d.delta ≠ 0 := h
  obtain ⟨lo,hi,i,_⟩ := marker_age y.1 n a d rfl rfl age ne
  refine ⟨⟨lo,hi,?_⟩,marker_frame p a y.1 n y.2 d rfl rfl rfl (d.support ne).1,dest⟩
  change y.2 ≤ 2^(n-d.lag-2)
  rw [i]
  exact small

def physicalRows (p : Path) (t k dst : ℕ)
    (A : ℕ → ℕ → ℕ → ℚ) (pos : ∀ a i x, 0 ≤ A a i x) (n : ℕ) :=
  let a := t+k+9-n
  physicalRow p a n dst (A a) (pos a)

theorem physical_incoming (p : Path) (t k dst z : ℕ) (guard : Bool) (M : ℚ)
    (A : ℕ → ℕ → ℕ → ℚ) (pos : ∀ a i x, 0 ≤ A a i x)
    (hz : z < 2049) (dest : dst % 2049 = ((p.site (t+k)).val*512+z) % 2049)
    (table : ∀ j < 2^k, suffixTable (rowsJ (physicalRows p t k dst A pos)) guard z k j ≤ M) :
    let w := physicalRows p t k dst A pos
    (if guard then (w 9).cost 9 else 0) + ∑ i ∈ range k, (w (i+10)).cost (i+10) ≤ M := by
  refine price_rows _ p t k z guard M hz ?_ ?_ table
  · intro _
    unfold physicalRows
    simp only [Nat.add_sub_cancel]
    exact physical_aligned p (t+k) 9 dst z dest (A (t+k)) (pos (t+k))
  · intro i hi
    unfold physicalRows
    rw [show t+k+9-(i+10)=t+(k-(i+1)) by omega]
    apply physical_aligned
    rw [show t+(k-(i+1))+(i+10-9)=t+k by omega]
    exact dest
theorem marker_cutoff (p : Path) (a n dst : ℕ) (y : ℕ × ℕ)
    (hy : y ∈ markerSites) (late : 19 < n) :
    (markerLeg p a n dst y).delta = 0 := by
  by_contra ne
  have age := (mem_Icc.mp (mem_product.mp (mem_filter.mp hy).1).1).2
  exact late.not_ge (marker_age y.1 n a (markerLeg p a n dst y) rfl rfl age ne).2.2.2

theorem physical_cost (p : Path) (a n dst : ℕ) (A : ℕ → ℕ → ℚ)
    (pos : ∀ i x, 0 ≤ A i x) :
    (physicalRow p a n dst A pos).cost n =
      ∑ y ∈ markerSites, A y.1 y.2 * (markerLeg p a n dst y).delta := by
  refine sum_congr rfl fun y hy => ?_
  let d := markerLeg p a n dst y
  change A (n-d.lag-2) y.2 * d.delta = A y.1 y.2 * d.delta
  by_cases h : d.delta = 0
  · simp [h]
  have mem : y ∈ markerSites := hy
  have age := (mem_Icc.mp (mem_product.mp (mem_filter.mp mem).1).1).2
  rw [(marker_age y.1 n a d rfl rfl age h).2.2.1]
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
