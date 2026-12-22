import Uniform2754OrderedGapPaidStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open _root_.Uniform2754.Small.Packed.Columns
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {n u c k m s : ℕ} {b : Fin 11} {i : Bool} {P : Policy} {V : Tier → ℚ}
    {W : ℕ → Paired.Window} {w : Paired.Window} {v : ℕ → ℕ}

theorem chosen_finish (h : P b.val i w = some m) (nn : ∀ t, 0 ≤ V t) :
    finish n u b c P V i w ≤ terminalMix n u b c i w m V (growFrom n c V 0) := by
  have pos : 0 ≤ terminalMix n u b c i w m V (growFrom n c V 0) := by
    unfold terminalMix
    rw [mix_eq _ _ _ _ (le_refl m)]
    exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mass_nn ..) (mul_nonneg (shortKernel_nn ..) (nn _)))
      (remainder_nn _ _ _ _ _ (fun _ => nn _))
  simp only [finish,h,chooseCost,max_eq_right pos]
  exact min_le_right ..

def readRate (n u : ℕ) (b : Fin 11) (c : ℕ) (i : Bool) (w : Paired.Window) (p t : ℕ) :=
  latePart u b.val w t * shortKernel u n b c w.k i p t

theorem chosen_row (h : P b.val i w = some m) (nn : ∀ t, 0 ≤ V t) :
    finish n u b c P V i w ≤
      (∑ p ∈ range m, ∑ t ∈ range (m-p), headPart n u b.val w p *
        readRate n u b c i (forget w) p t * V (upperTier n c w (w.k+p+t))) +
      remainder n u b.val w m (growFrom n c V 0) := by
  refine (chosen_finish h nn).trans ?_
  rw [terminalMix,mix_eq _ _ _ _ (le_refl m)]
  refine add_le_add (le_of_eq ?_) le_rfl
  refine sum_congr rfl fun p _ => ?_
  simp only [mass_eq,mul_ite,mul_zero,ite_mul,zero_mul,←sum_filter]
  rw [show (range m).filter (fun t => p+t < m) = range (m-p) by
    ext t;simp only [mem_filter,mem_range];omega]
  simp only [readRate,forget,mul_assoc]

theorem terminal_group (h : ∀ z < s, P b.val i (W z) = some m)
    (same : ∀ z < s, forget (W z) = w) (nn : ∀ t, 0 ≤ V t) :
    (∑ z ∈ range s, Directed.state (v z) * finish n u b c P V i (W z)) ≤
    (∑ p ∈ range m, ∑ z ∈ range s, ∑ t ∈ range (m-p),
      Directed.state (v z) * headPart n u b.val (W z) p * readRate n u b c i w p t *
        V (upperTier n c (W z) ((W z).k+p+t))) +
    ∑ z ∈ range s, Directed.state (v z) * remainder n u b.val (W z) m (growFrom n c V 0) := by
  rw [sum_comm (s:=range m),←sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  have hz' := mem_range.mp hz
  have E := mul_le_mul_of_nonneg_left (chosen_row (n:=n) (u:=u) (c:=c) (h z hz') nn)
    (show 0 ≤ Directed.state (v z) by unfold Directed.state;positivity)
  simpa only [same z hz',mul_add,mul_sum,mul_assoc] using E

/-- A band fixes the age-three badge. Its first position can have a
nonzero age-three count. -/
def digitTier (n c : ℕ) (w : Paired.Window) (first tz highBit d : ℕ) : Tier :=
  let recent := min n (w.k+w.x+w.y+first+d)
  let high := min recent (highBit + (if w.tx=0 then 0 else 1) + (if w.ty=0 then 0 else 1))
  ⟨recent,high,min (recent-high) (if c=0 ∧ tz≠0 then 1 else 0)⟩

theorem tier_band (hc : c < 2) {x : Paired.Window} (hw : forget x = w)
    {z first tz : ℕ} (hz : x.z=first+z) (ht : x.tz=tz) (p t : ℕ) :
    upperTier n c x (x.k+p+t) =
      digitTier n c w first tz (min 1 (w.k+p+t)) (z+p+t) := by
  subst w
  simp only [upperTier,digitTier,forget,if_pos hc,hz,ht]
  rw [show x.k+p+t+x.x+x.y+(first+z)=x.k+x.x+x.y+first+(z+p+t) by omega]
  by_cases ht : x.tx=0 <;> by_cases hy : x.ty=0 <;>
    by_cases h : c=0 <;> by_cases g : tz=0 <;> simp [ht,hy,h,g]

def bandRate (n u : ℕ) (b : Fin 11) (c : ℕ) (i : Bool) (w : Paired.Window)
    (a p t : ℕ) :=
  if min 1 (w.k+p+t)=a then readRate n u b c i w p t else 0

theorem early_bands (hc : c < 2)
    (same : ∀ z < s, forget (W z) = w) {first tz : ℕ}
    (band : ∀ z < s, (W z).z = first+z ∧ (W z).tz=tz) :
    (∑ p ∈ range m, ∑ z ∈ range s, ∑ t ∈ range (m-p),
      Directed.state (v z) * headPart n u b.val (W z) p * readRate n u b c i w p t *
        V (upperTier n c (W z) ((W z).k+p+t))) =
    ∑ a ∈ range 2, ∑ p ∈ range m, ∑ z ∈ range s, ∑ t ∈ range (m-p),
      Directed.state (v z) * headPart n u b.val (W z) p * bandRate n u b c i w a p t *
        V (digitTier n c w first tz a (z+p+t)) := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have h := mem_range.mp hz
  rw [tier_band hc (same z h) (band z h).1 (band z h).2]
  simp only [bandRate,mul_ite,ite_mul,mul_zero,zero_mul]
  simp [sum_ite_eq,show min 1 (w.k+p+t) < 2 by omega]

#print axioms early_bands

def receipt (s m c : ℕ) (v : ℕ → ℕ) (A : ℕ → ℕ → ℕ)
    (H : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  _root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.Small.Packed.Columns.base
    (packedShort _root_.Uniform2754.Small.Packed.Columns.base s m
      (_root_.Uniform2754.Small.Packed.Columns.word _root_.Uniform2754.Small.Packed.Columns.base
        s m (fun p z => v z * A z p)) H) (d+c*(s+m-1))

theorem paid_early (hc : c < 2) (hu : Width u)
    (h : ∀ z < s, P b.val i (W z) = some m)
    (same : ∀ z < s, forget (W z) = w) (nn : ∀ t, 0 ≤ V t)
    {first tz : ℕ} (band : ∀ z < s, (W z).z = first+z ∧ (W z).tz=tz)
    {A : ℕ → ℕ → ℕ} (fit : Bounded s m (fun p z => v z * A z p))
    (top : ∀ z < s, ∀ p < m, headPart n u b.val (W z) p ≤ Directed.head p (A z p))
    {H : ℕ → ℕ → ℕ → ℕ → ℕ}
    (size : ∀ a < 2, ∀ j < 2, ∀ p < m, ∀ t < m-p, H a j p t ≤ 2^64)
    (bound : ∀ a < 2, ∀ p < m, ∀ t < m-p,
      bandRate n u b c i w a p t ≤ Directed.kernel p (H a c p t)) :
    (∑ z ∈ range s, Directed.state (v z) * finish n u b c P V i (W z)) ≤
    (∑ a ∈ range 2, ∑ d ∈ range (s+m-1),
      Directed.bill (receipt s m c v A (H a) d) * V (digitTier n c w first tz a d)) +
    ∑ z ∈ range s, Directed.state (v z) * remainder n u b.val (W z) m (growFrom n c V 0) := by
  refine (terminal_group h same nn).trans ?_
  rw [early_bands hc same band]
  refine add_le_add (sum_le_sum fun a ha => ?_) le_rfl
  have ea := mem_range.mp ha
  apply Directed.short_price fit top (size a ea) hc _ (bound a ea)
    (C:=fun d => V (digitTier n c w first tz a d)) (fun _ _ => nn _)
  intro p _ t _
  unfold bandRate
  split
  · rw [readRate,latePart_eq hu b.isLt]
    exact mul_nonneg (by positivity) (shortKernel_nn ..)
  exact le_rfl

#print axioms paid_early

private theorem offset_sum (m p : ℕ) (hp : p < m) (f : ℕ → ℚ) :
    (∑ t ∈ range (m-p), f t) = ∑ r ∈ range m, if p ≤ r then f (r-p) else 0 := by
  let g := fun r => if p ≤ r then f (r-p) else 0
  have h := sum_range_add g p (m-p)
  rw [Nat.add_sub_of_le hp.le] at h
  have z : ∑ r ∈ range p, g r = 0 :=
    sum_eq_zero fun r hr => if_neg (not_le.mpr (mem_range.mp hr))
  change _ = ∑ r ∈ range m, g r
  rw [h,z,zero_add]
  simp [g]

def lateRate (n u : ℕ) (b : Fin 11) (c : ℕ) (i : Bool) (w : Paired.Window)
    (r p : ℕ) :=
  if p ≤ r then readRate n u b c i w p (r-p) else 0

private theorem later_tier (hc : 2 ≤ c) (x : Paired.Window) (p t : ℕ) :
    upperTier n c x (x.k+p+t) = upperTier n c (forget x) ((forget x).k+(p+t)) := by
  by_cases ht : x.tx=0 <;> by_cases hy : x.ty=0 <;>
    simp [upperTier,forget,not_lt.mpr hc,show c≠0 by omega,add_assoc,ht,hy]

theorem late_bins (hc : 2 ≤ c) (same : ∀ z < s, forget (W z) = w) :
    (∑ p ∈ range m, ∑ z ∈ range s, ∑ t ∈ range (m-p),
      Directed.state (v z) * headPart n u b.val (W z) p * readRate n u b c i w p t *
        V (upperTier n c (W z) ((W z).k+p+t))) =
    ∑ r ∈ range m, (∑ p ∈ range m,
      column (range s) (fun z => Directed.state (v z)) W n u b.val p * lateRate n u b c i w r p) *
      V (upperTier n c w (w.k+r)) := by
  simp only [column,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [offset_sum m p (mem_range.mp hp)]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : p ≤ r
  · simp only [if_pos h,later_tier hc,same z (mem_range.mp hz),Nat.add_sub_of_le h,lateRate]
  · simp [lateRate,h]

theorem paid_late (hc : 2 ≤ c) (hu : Width u)
    (h : ∀ z < s, P b.val i (W z) = some m)
    (same : ∀ z < s, forget (W z) = w) (nn : ∀ t, 0 ≤ V t)
    {A : ℕ → ℕ → ℕ} (fit : Bounded s m (fun p z => v z * A z p))
    (top : ∀ z < s, ∀ p < m, headPart n u b.val (W z) p ≤ Directed.head p (A z p))
    {N : ℕ} {K : ℕ → ℕ → ℕ} (size : ∀ p < m, ∀ j < N, K p j ≤ 2^64)
    {idx : ℕ → ℕ} (slot : ∀ r < m, idx r < N)
    (bound : ∀ r < m, ∀ p < m, lateRate n u b c i w r p ≤ Directed.kernel p (K p (idx r))) :
    (∑ z ∈ range s, Directed.state (v z) * finish n u b c P V i (W z)) ≤
    (∑ r ∈ range m, Directed.bill (_root_.Uniform2754.Small.Packed.limb
      _root_.Uniform2754.Small.Packed.Columns.base
      (_root_.Uniform2754.Small.Packed.Columns.scatter s m
        (_root_.Uniform2754.Small.Packed.Columns.word _root_.Uniform2754.Small.Packed.Columns.base
          s m (fun p j => v j * A j p))
        (fun p => _root_.Alias29.Radix.encode _root_.Uniform2754.Small.Packed.Columns.base N (K p)))
      (idx r)) * V (upperTier n c w (w.k+r))) +
    ∑ z ∈ range s, Directed.state (v z) * remainder n u b.val (W z) m (growFrom n c V 0) := by
  refine (terminal_group h same nn).trans ?_
  rw [late_bins hc same]
  refine add_le_add (sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (nn _)) le_rfl
  have er := mem_range.mp hr
  apply Directed.scatter_le fit top size (slot r er) _ (bound r er)
  intro p _
  unfold lateRate
  split
  · rw [readRate,latePart_eq hu b.isLt]
    exact mul_nonneg (by positivity) (shortKernel_nn ..)
  exact le_rfl

#print axioms paid_late
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
