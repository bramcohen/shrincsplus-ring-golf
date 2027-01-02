import Uniform2752LargeSweepOrdinary
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Contacts

theorem unique_finish {X : Type} (S : Finset X) (d : X → Leg) (s : ℕ)
    (start : ∀ x, (d x).start = s)
    (inj : Function.Injective (fun x => (d x).finish)) : uniqueLag S d := by
  intro x _ y _ hx hy eq
  have a := (d x).support hx
  have b := (d y).support hy
  apply inj
  change (d x).finish = (d y).finish
  unfold Leg.lag at eq
  have := start x
  have := start y
  omega

def priorRate (A : ℕ → ℚ) (s n : ℕ) := if n ≤ s then A (s-n) else 0

theorem physical_pair (p : Path) (s dst : ℕ) (roots : Finset ℕ) (guard : Bool)
    (target : if guard then distant p s dst else normalTarget p s dst)
    (A : ℕ → ℚ) (pos : ∀ t, 0 ≤ A t) :
    (∑ t ∈ roots, A t * (legD p t s dst).delta) +
      (∑ t ∈ roots, A t * (legO p t s dst).delta) ≤
      (if guard then 10*priorRate A s 9 + 4*priorRate A s 10 + priorRate A s 11
        else 4*priorRate A s 10 + priorRate A s 11) / 2048 := by
  let d := fun t => legD p t s dst
  let o := fun t => legO p t s dst
  have hd : uniqueLag roots d := unique_finish roots d s (fun _ => rfl) (fun _ _ h => h)
  have ho : uniqueLag roots o := unique_finish roots o s (fun _ => rfl)
    (fun _ _ h => Nat.succ.inj h)
  have lowD (t) (_ : t ∈ roots) (h : (d t).delta ≠ 0) :
      (if guard then 9 else 10) ≤ (d t).lag := by
    cases guard
    · exact normal_min p t 0 (d t) (placed_D p t) rfl target h
    · exact guard_D_min p t s dst target h
  have lowO (t) (_ : t ∈ roots) (h : (o t).delta ≠ 0) :
      (if guard then 8 else 9) ≤ (o t).lag := by
    cases guard
    · have q := normal_min p t 1 (o t) (placed_O p t) rfl target h
      change 10 ≤ s-t at q
      change 9 ≤ s-(t+1)
      omega
    · exact guard_O_min p t s dst target h
  apply le_trans _ (weighted_pair roots roots d o guard (priorRate A s)
    (fun _ => by unfold priorRate; split; exact pos _; exact le_rfl) hd ho lowD lowO)
  refine le_of_eq (congrArg₂ (· + ·) (sum_congr rfl fun t _ => ?_)
    (sum_congr rfl fun t _ => ?_))
  · by_cases h : (d t).delta = 0
    · simp only [d] at h ⊢
      rw [h,mul_zero,mul_zero]
    have lt : t < s := ((d t).support h).1
    rw [priorRate,if_pos (show (d t).lag ≤ s from Nat.sub_le _ _),show s-(d t).lag = t by change s-(s-t)=t; omega]
  · by_cases h : (o t).delta = 0
    · simp only [o] at h ⊢
      rw [h,mul_zero,mul_zero]
    have lt : t+1 < s := ((o t).support h).1
    rw [priorRate,if_pos (show (o t).lag+1 ≤ s by change s-(t+1)+1 ≤ s; omega),show s-((o t).lag+1) = t by change s-(s-(t+1)+1)=t; omega]
end
noncomputable section
set_option autoImplicit false
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Contacts

/-- The charge indexed by a physical source turn, before truncation. -/
def sourceCost (p : Path) (s dst : ℕ) (A : ℕ → ℕ → ℕ → ℚ)
    (pos : ∀ a i x, 0 ≤ A a i x) (a : ℕ) :=
  (physicalRow p a (s-a) dst (A a) (pos a)).cost (s-a)

theorem source_nonneg (p : Path) (s dst : ℕ) (A : ℕ → ℕ → ℕ → ℚ)
    (pos : ∀ a i x, 0 ≤ A a i x) (a : ℕ) :
    0 ≤ sourceCost p s dst A pos a := by
  rw [sourceCost,physical_cost]
  exact sum_nonneg fun y _ => mul_nonneg (pos _ _ _) (Leg.nonneg _)

theorem source_span (p : Path) (s dst : ℕ) (A : ℕ → ℕ → ℕ → ℚ)
    (pos : ∀ a i x, 0 ≤ A a i x) (a : ℕ) (guard : Bool)
    (target : if guard then distant p s dst else normalTarget p s dst)
    (ne : sourceCost p s dst A pos a ≠ 0) :
    (if guard then 9 else 10) ≤ s-a ∧ s-a ≤ 19 := by
  rw [sourceCost,physical_cost] at ne
  obtain ⟨y,hy,h⟩ := exists_ne_zero_of_sum_ne_zero ne
  let d := markerLeg p a (s-a) dst y
  have nz : d.delta ≠ 0 := right_ne_zero_of_mul h
  have live : a+2+y.1 < a+(s-a) := (d.support nz).1
  have start : d.start = s := by change a+(s-a)=s; omega
  have src : placed p a (y.1+2) d.src :=
    placed_marker p a y.1 y.2 (mem_filter.mp hy).2
  have endtime : d.finish = a+(y.1+2) := by change a+2+y.1=a+(y.1+2); omega
  refine ⟨?_,le_of_not_gt (fun late => nz (marker_cutoff p a (s-a) dst y hy late))⟩
  have dstEq : d.dst = dst := rfl
  cases guard
  · rw [← start,← dstEq] at target
    simpa [start] using normal_min p a (y.1+2) d src endtime target nz
  · rw [← start,← dstEq] at target
    simpa [start] using guard_placed_min p a (y.1+2) d src endtime target nz
theorem reverse_span (t k : ℕ) (guard : Bool) (roots : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ a, 0 ≤ f a) (full : t = 0 ∨ k = 10)
    (span : ∀ a, f a ≠ 0 →
      (if guard then 9 else 10) ≤ t+k+9-a ∧ t+k+9-a ≤ 19) :
    ∑ a ∈ roots, f a ≤ (if guard then f (t+k) else 0) +
      ∑ i ∈ range k, f (t+k+9-(i+10)) := by
  let r := fun i => t+k+9-(i+10)
  let U := (range k).image r
  have inj : Set.InjOn r (↑(range k)) := by
    intro i hi j hj eq
    have := mem_range.mp hi
    have := mem_range.mp hj
    unfold r at eq
    omega
  have fresh : t+k ∉ U := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    have := mem_range.mp hi
    unfold r at e
    omega
  calc
    _ ≤ ∑ a ∈ insert (t+k) U, f a := by
      let F := roots.filter fun a => f a ≠ 0
      have sub : F ⊆ insert (t+k) U := by
        intro a ha
        obtain ⟨lo,hi⟩ := span a (mem_filter.mp ha).2
        rw [mem_insert]
        by_cases eq : a = t+k
        · exact Or.inl eq
        · right
          refine mem_image.mpr ⟨t+k+9-a-10,mem_range.mpr ?_,?_⟩ <;>
            (try simp only [r]) <;> split at lo <;> omega
      have h : ∑ a ∈ roots, f a = ∑ a ∈ F, f a := by
        symm
        refine sum_subset (filter_subset _ _) fun a ha hn => ?_
        exact Classical.byContradiction fun h => hn (mem_filter.mpr ⟨ha,h⟩)
      rw [h]
      exact sum_le_sum_of_subset_of_nonneg sub fun a _ _ => hf a
    _ = _ := by
      rw [sum_insert fresh,sum_image inj]
      cases guard
      · have hz : f (t+k) = 0 := by
          by_contra h
          have := (span (t+k) h).1
          simp at this
        rw [hz]
        rfl
      · rfl
theorem source_physical (p : Path) (t k dst n : ℕ) (le : n ≤ t+k+9)
    (A : ℕ → ℕ → ℕ → ℚ) (pos : ∀ a i x, 0 ≤ A a i x) :
    sourceCost p (t+k+9) dst A pos (t+k+9-n) =
      (physicalRows p t k dst A pos n).cost n := by
  unfold sourceCost physicalRows
  rw [show t+k+9-(t+k+9-n)=n by omega]

theorem source_price (p : Path) (t k dst : ℕ) (guard : Bool)
    (roots : Finset ℕ) (A : ℕ → ℕ → ℕ → ℚ) (pos : ∀ a i x, 0 ≤ A a i x)
    (full : t = 0 ∨ k = 10)
    (target : if guard then distant p (t+k+9) dst else normalTarget p (t+k+9) dst)
    (M : ℚ)
    (table : ∀ z, (if guard then 512 else 1024) ≤ z → z ≤ (if guard then 2048 else 1536) →
      ∀ j < 2^k, suffixTable (rowsJ (physicalRows p t k dst A pos)) guard z k j ≤ M) :
    ∑ a ∈ roots, sourceCost p (t+k+9) dst A pos a ≤ M := by
  have band : ∃ z, (if guard then 512 else 1024) ≤ z ∧ z ≤ (if guard then 2048 else 1536) ∧
      dst % 2049 = ((p.site (t+k)).val * 512 + z) % 2049 := by
    cases guard
    · obtain ⟨a,g,h,eq,span⟩ := (show normalTarget p (t+k+9) dst from target)
      exact placed_band p a g dst (t+k) h (by omega) eq
    · exact guard_band p (t+k) dst target
  obtain ⟨z,lo,hi,dest⟩ := band
  have cap := physical_incoming p t k dst z guard M A pos
    (by split at hi <;> omega) dest (table z lo hi)
  apply (reverse_span t k guard roots _ (source_nonneg p (t+k+9) dst A pos) full
    (fun a => source_span p (t+k+9) dst A pos a guard target)).trans
  refine le_trans (le_of_eq ?_) cap
  have nine := source_physical p t k dst 9 (by omega) A pos
  rw [Nat.add_sub_cancel] at nine
  rw [nine]
  exact congrArg (_ + ·) (sum_congr rfl fun i hi =>
    source_physical p t k dst (i+10) (by have := mem_range.mp hi; omega) A pos)
/-- The table only needs the actual available lags. For dates before
turn nine there is no contributing X marker. -/
def tableBound (p : Path) (s dst : ℕ) (guard : Bool)
    (A : ℕ → ℕ → ℕ → ℚ) (pos : ∀ a i x, 0 ≤ A a i x) (M : ℚ) : Prop :=
  if s < 9 then 0 ≤ M else
    let t := s-19
    let k := min 10 (s-9)
    ∀ z, (if guard then 512 else 1024) ≤ z → z ≤ (if guard then 2048 else 1536) →
      ∀ j < 2^k, suffixTable (rowsJ (physicalRows p t k dst A pos)) guard z k j ≤ M

theorem source_total (p : Path) (s dst : ℕ) (guard : Bool)
    (roots : Finset ℕ) (A : ℕ → ℕ → ℕ → ℚ) (pos : ∀ a i x, 0 ≤ A a i x)
    (target : if guard then distant p s dst else normalTarget p s dst)
    (M : ℚ) (bound : tableBound p s dst guard A pos M) :
    ∑ a ∈ roots, sourceCost p s dst A pos a ≤ M := by
  unfold tableBound at bound
  split at bound
  next early =>
    refine le_trans (le_of_eq (sum_eq_zero fun a _ => ?_)) bound
    by_contra ne
    have lo := (source_span p s dst A pos a guard target ne).1
    split at lo <;> omega
  next late =>
    have eq : s-19+min 10 (s-9)+9 = s := by omega
    have h := source_price p (s-19) (min 10 (s-9)) dst guard roots A pos
      (by omega) (by rw [eq]; exact target) M bound
    rw [eq] at h
    exact h
def neighbor (p : Path) (d : Leg) :=
  ∃ e ≤ 2, (d.src+1) % 2049 = ((p.site d.finish).val+e) % 2049

theorem neighbor_frame (p : Path) (d : Leg) (near : neighbor p d)
    (live : d.live) (dest : normalTarget p d.start d.dst) (short : d.lag ≤ 9) :
    d.exitFrame := by
  obtain ⟨e,he,src⟩ := near
  obtain ⟨a,g,site,time,span⟩ := dest
  let b := d.start-9
  unfold Leg.lag at short
  unfold Leg.live at live
  have before : b ≤ d.finish := by unfold b; omega
  have le : b ≤ a := by unfold b; omega
  obtain ⟨x,hx,dst⟩ := placed_shift p a g _ site b le
  let base := (p.site b).val*2^(d.finish-b)
  refine ⟨base,bitWord p b (d.finish-b)+e,1024+x,?_,?_,by omega,?_,?_⟩
  · have eq := position p b (d.finish-b)
    rw [Nat.add_sub_of_le before] at eq
    rw [src,eq,Nat.mod_add_mod,add_assoc]
    rfl
  · unfold base
    rw [mul_assoc,← pow_add,show d.finish-b+(d.start-d.finish)=a-b+g by omega,
      dst,add_assoc]
  · have : x ≤ 2^9 := hx.trans (Nat.pow_le_pow_right (by decide) (by unfold b; omega))
    omega
  · have smallW : bitWord p b (d.finish-b) < 2^(d.finish-b) := small _ _
    have pow : 2^(d.finish-b) ≤ 2^(9-(d.start-d.finish)) :=
      Nat.pow_le_pow_right (by decide) (by unfold b; omega)
    omega

theorem neighbor_lag (p : Path) (d : Leg) (guard : Bool) (near : neighbor p d)
    (target : if guard then distant p d.start d.dst else normalTarget p d.start d.dst)
    (ne : d.delta ≠ 0) : (if guard then 9 else 10) ≤ d.lag := by
  obtain ⟨live,_,hit⟩ := d.support ne
  cases guard
  · exact (exit_lag d (neighbor_frame p d near live target) ne).ge
  · obtain ⟨x,hx,src⟩ := near
    obtain ⟨z,lo,hi,dst⟩ := distant_shift p d.start d.dst d.finish target live.le
    change 9 ≤ d.start-d.finish
    by_contra bad
    exact guard_exit src hx dst lo hi (small _ _) (by omega) hit
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
