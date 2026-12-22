import Uniform2754OrderedGapRemainder

-- Uniform2754OrderedGapTerminalMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
variable {n u c k : ℕ} {b : Fin 11} {w : Paired.Window} {i : Bool}

/-- Action of a terminal block on the constant price one. -/
def shortKernel (u n : ℕ) (b : Fin 11) (c k : ℕ) (i : Bool) :=
  Arrival.transformed (fun x y => max 0 (shortCell u n b c k i (fun _ => 1) x y))

theorem short_factor (V : ℕ → ℚ) (x y : ℕ) :
    shortCell u n b c k i V x y =
      shortCell u n b c k i (fun _ => 1) x y * V (k+x+y) := by
  unfold shortCell avg
  simp only [div_mul_eq_mul_div,sum_mul,mul_assoc,mul_one]
  congr 1
  refine sum_congr rfl fun f _ => sum_congr rfl fun d _ => ?_
  simp only [mul_comm (V (k+x+y))]

theorem short_transform (V : ℕ → ℚ) (nn : ∀ a, 0 ≤ V a) (m p t : ℕ) :
    Arrival.transformed (retained m (shortCell u n b c k i V)) p t =
      if p+t < m then shortKernel u n b c k i p t * V (k+p+t) else 0 := by
  unfold Arrival.transformed shortKernel
  split
  · rename_i h
    rw [Arrival.transformed,sum_mul]
    refine sum_congr rfl fun a ha => ?_
    have z := mem_range.mp ha
    rw [retained,if_pos (by omega),short_factor,show k+a+(p-a+t)=k+p+t by omega,
      mul_assoc,max_mul_of_nonneg _ _ (nn _),zero_mul]
  rename_i h
  refine sum_eq_zero fun a ha => ?_
  have z := mem_range.mp ha
  rw [retained,if_neg (by omega),mul_zero]

theorem shortKernel_nn (p t : ℕ) : 0 ≤ shortKernel u n b c k i p t := by
  unfold shortKernel Arrival.transformed
  exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)

def mix (n u b : ℕ) (w : Paired.Window) (m : ℕ) (K : ℕ → ℕ → ℚ) :=
  let e := w.y-Arrival.bit w.ty
  let d := n-w.k-w.x-e
  let P := Arrival.top n u b w
  let T := Arrival.line (Arrival.unit u b) ^ e
  ∑ p ∈ range (d+1), ∑ t ∈ range (e+1),
    ((P.coeff p:ℚ) * (T.coeff t:ℚ)) / (den u b:ℚ)^(p+t) *
      (if p+t < m then K p t else 0)

theorem mix_bound {m a : ℕ} {A K : ℕ → ℕ → ℚ}
    (h : ∀ p t, Arrival.transformed (retained m A) p t ≤ if p+t < m then K p t else 0) :
    contractCost n u a w (retained m A) ≤ mix n u a w m K := by
  unfold contractCost Arrival.dotCost mix
  dsimp only
  refine sum_le_sum fun p _ => sum_le_sum fun t _ => ?_
  exact mul_le_mul_of_nonneg_left (h p t) (by positivity)

def terminalMix (n u : ℕ) (b : Fin 11) (c : ℕ) (i : Bool) (w : Paired.Window)
    (m : ℕ) (V : Tier → ℚ) (L : ℕ → ℚ) :=
  mix n u b.val w m (fun p t => shortKernel u n b c w.k i p t *
    V (upperTier n c w (w.k+p+t))) + remainder n u b.val w m L

theorem terminal_bound {s : Summary} (fit : FitsSummary n w s) (V : Tier → ℚ)
    (nn : ∀ a, 0 ≤ V a) (mono : ∀ a d, a.Below d → V a ≤ V d)
    (m : ℕ) (L : ℕ → ℚ) :
    splitCost n u b.val w m (shortCell u n b c (s.pop 0) i
      (fun r => V (grouping n c s r))) L ≤ terminalMix n u b c i w m V L := by
  rw [fit.k]
  refine add_le_add (mix_bound ?_) le_rfl
  intro p t
  rw [short_transform _ (fun _ => nn _) m p t]
  split
  · exact mul_le_mul_of_nonneg_left (mono _ _ (grouping_below fit ..)) (shortKernel_nn ..)
  exact le_rfl

#print axioms terminal_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

-- Uniform2754OrderedGapFlow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {n u b k : ℕ} {w : Paired.Window} {i : Bool}

def flowDigit (n b : ℕ) (m : Mask) (P : ℕ → ℚ) (s : ℕ) :=
  let R := ⌊P 1⌋₊ + 1
  (unpack R ⌊P R⌋₊ s : ℚ) / ((16:ℚ)^n * radix b) / discount m / (radix b:ℚ)^n

theorem flowDigit_nn (P : ℕ → ℚ) (m : Mask) (s : ℕ) : 0 ≤ flowDigit n b m P s := by
  unfold flowDigit discount
  split <;> positivity

theorem read_sum (n b : ℕ) (m : Mask) (P : ℕ → ℚ) (F : ℕ → ℚ) :
    readPrice n b P F / discount m / (radix b:ℚ)^n =
      ∑ s ∈ range (n+1), flowDigit n b m P s * F s := by
  simp only [readPrice,extractSum,flowDigit,sum_div]
  exact sum_congr rfl fun _ _ => by ring

def scatter (w : Paired.Window) (n a s : ℕ) (hit : Bool) : Paired.Window :=
  let rem := min w.y (n-w.x-a)
  ⟨s,a-s,w.x,rem,if hit then 2 else 0,w.tx,if rem=0 then 0 else w.ty⟩

theorem scatter_eq (w : Paired.Window) (n a s : ℕ) (m : Mask) :
    projectedWindow w n a s m = scatter w n a s (decide m.Nonempty) := by
  simp [projectedWindow,scatter]

abbrev Port := Bool × Bool

def port (i : Bool) (d : Mask) : Port := (pending d,decide (needMask i d).Nonempty)

def weightAt (u b n k : ℕ) (i : Bool) (x y : ℕ) (r : Bits 4) (d : Mask) (s : ℕ) :=
  let m := needMask i d
  flowDigit n b m (matrixPower u b n k (counts x y) m (stencil b r) false d) s

def flow (u b n k : ℕ) (i : Bool) (z : Port) (s x y : ℕ) :=
  avg fun r : Bits 4 => ∑ d : Mask, if port i d = z then weightAt u b n k i x y r d s else 0

theorem flow_nn (z : Port) (s x y : ℕ) : 0 ≤ flow u b n k i z s x y := by
  unfold flow avg
  refine div_nonneg (sum_nonneg fun r _ => sum_nonneg fun d _ => ?_) (by positivity)
  split
  · exact flowDigit_nn ..
  exact le_rfl

theorem whole_sum (u b n : ℕ) (w : Paired.Window) (i j : Bool)
    (F : Bool → Paired.Window → ℚ) (x y : ℕ) :
    avg (fun r => wholeRow u b n w i j (fun o _ => F o) r (counts x y)) =
      ∑ z : Port, ∑ s ∈ range (n+1), flow u b n w.k i z s x y *
        F z.1 (scatter w n (w.k+x+y) s z.2) := by
  let G := fun (z : Port) s => F z.1 (scatter w n (w.k+x+y) s z.2)
  have one (r : Bits 4) :
      wholeRow u b n w i j (fun o _ => F o) r (counts x y) =
        ∑ z : Port, ∑ s ∈ range (n+1), (∑ d : Mask, if port i d = z then
          weightAt u b n w.k i x y r d s else 0) * G z s := by
    simp only [wholeRow,read_sum,counts,Bool.false_eq_true,if_false,if_true,scatter_eq]
    conv_rhs =>
      simp only [sum_mul,ite_mul,zero_mul]
      arg 2
      ext z
      rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_ite_eq,if_pos (mem_univ _)]
    rfl
  simp only [one,avg,flow,div_mul_eq_mul_div,←sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  simp only [G,sum_mul]

#print axioms whole_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

-- Uniform2754OrderedGapFullMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {n u b k : ℕ} {w : Paired.Window} {i j : Bool}

def fullKernel (u b n k : ℕ) (i : Bool) (z : Port) (s : ℕ) :=
  Arrival.transformed (flow u b n k i z s)

def deliver (u b n : ℕ) (i : Bool) (w : Paired.Window)
    (F : Bool → Paired.Window → ℚ) (p t : ℕ) :=
  ∑ z : Port, ∑ s ∈ range (n+1), fullKernel u b n w.k i z s p t *
    F z.1 (scatter w n (w.k+p+t) s z.2)

theorem full_transform (F : Bool → Paired.Window → ℚ) (nn : ∀ o v, 0 ≤ F o v)
    (m p t : ℕ) :
    Arrival.transformed (retained m (fun x y =>
      avg fun r => wholeRow u b n w i j (fun o _ => F o) r (counts x y))) p t =
      if p+t < m then deliver u b n i w F p t else 0 := by
  unfold Arrival.transformed
  split
  · rename_i h
    let U := fun a (z : Port) s => (p.choose a:ℚ) *
      flow u b n w.k i z s a (p-a+t) * F z.1 (scatter w n (w.k+p+t) s z.2)
    refine Eq.trans (b:=∑ a ∈ range (p+1), ∑ z : Port, ∑ s ∈ range (n+1), U a z s)
      (sum_congr rfl ?_) ?_
    · intro a ha
      have z := mem_range.mp ha
      rw [retained,if_pos (by omega),whole_sum,show w.k+a+(p-a+t)=w.k+p+t by omega]
      rw [max_eq_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (flow_nn ..) (nn ..))]
      simp only [mul_sum,U,mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    simp only [U,fullKernel,Arrival.transformed,sum_mul]
  rename_i h
  refine sum_eq_zero fun a ha => ?_
  have z := mem_range.mp ha
  rw [retained,if_neg (by omega),mul_zero]

def fullMix (n u b : ℕ) (i : Bool) (w : Paired.Window) (m : ℕ)
    (F : Bool → Paired.Window → ℚ) (L : ℕ → ℚ) :=
  mix n u b w m (deliver u b n i w F) + remainder n u b w m L

theorem full_bound (F : Bool → Paired.Window → ℚ) (nn : ∀ o v, 0 ≤ F o v)
    (m : ℕ) (L : ℕ → ℚ) :
    splitCost n u b w m (fun x y =>
      avg fun r => wholeRow u b n w i j (fun o _ => F o) r (counts x y)) L ≤
      fullMix n u b i w m F L := by
  refine add_le_add (mix_bound ?_) le_rfl
  exact fun p t => (full_transform F nn m p t).le

#print axioms full_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

-- Uniform2754OrderedGapKernelEstimate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

abbrev Prices := Bool → Paired.Window → ℚ
def liftPrices (P : Prices) : Scalar := fun i _ => P i

structure KernelEstimate (n u : ℕ) (b : Fin 11) (c : ℕ) (V : Tier → ℚ)
    (Q : ℕ → Prices) (L : ℕ → ℕ → ℚ) : Prop where
  pos : ∀ a t, 0 ≤ L a t
  mono : ∀ a, Monotone (L a)
  nn : ∀ s, 0 ≤ V s
  better : ∀ s t, Tier.Below s t → V s ≤ V t
  out : ∀ t, t ≤ n → V (maxTier c t) ≤ L b.val t
  cap : ∀ a, a < b.val → ∀ i w,
    0 ≤ Q (a+1) i w ∧ Q (a+1) i w ≤ L a (min n (recentCount w))
  last : ∀ i w, recentCount w ≤ n → ∃ m,
    terminalMix n u b c i w m V (L b.val) ≤ Q b.val i w ∨
      growth n (L b.val) (recentCount w) ≤ Q b.val i w
  next : ∀ a, a < b.val → ∀ i w, recentCount w ≤ n → ∃ m,
    fullMix n u a i w m (Q (a+1)) (L a) ≤ Q a i w ∨
      growth n (L a) (recentCount w) ≤ Q a i w

theorem KernelEstimate.toSplit {n u c : ℕ} {b : Fin 11} {V : Tier → ℚ}
    {Q : ℕ → Prices} {L : ℕ → ℕ → ℚ} (h : KernelEstimate n u b c V Q L) :
    SplitEstimate n u b c (fun s r => V (grouping n c s r)) (fun a => liftPrices (Q a)) L := by
  refine ⟨h.pos,h.mono,fun _ _ => h.nn _,?_,fun a ha i _ w => h.cap a ha i w,?_,?_⟩
  · intro s w fit r
    exact (h.better _ _ (read_below fit c r)).trans (h.out _ (min_le_left ..))
  · intro i j w s fit
    obtain ⟨m,v⟩ := h.last i w fit.size
    exact ⟨m,v.imp_left ((terminal_bound fit V h.nn h.better m _).trans ·)⟩
  intro a ha i j w s fit
  obtain ⟨m,v⟩ := h.next a ha i w fit.size
  have nn := fun o z => (h.cap a ha o z).1
  exact ⟨m,v.imp_left ((full_bound (j:=j) (Q (a+1)) nn m _).trans ·)⟩

#print axioms KernelEstimate.toSplit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
