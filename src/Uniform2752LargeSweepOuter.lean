import Uniform2752LargeSweepRows

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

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

#print axioms physical_incoming
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
