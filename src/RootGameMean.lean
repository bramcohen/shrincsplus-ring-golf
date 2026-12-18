import RootIntegrationCombined
namespace Short2755.Primary.RootGame
open Windows Credit Coverage RateAudit Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {I : Type} [Fintype I]

theorem mono (μ : Law I) {f g : I → ℚ} (h : ∀ i, f i ≤ g i) :
    μ.ev f ≤ μ.ev g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)

theorem add (μ : Law I) (f g : I → ℚ) :
    μ.ev (fun i => f i + g i) = μ.ev f + μ.ev g := by
  simp only [Law.ev,mul_add,sum_add_distrib]
theorem sub (μ : Law I) (f g : I → ℚ) :
    μ.ev (fun i => f i - g i) = μ.ev f - μ.ev g := by
  simp only [Law.ev,mul_sub,sum_sub_distrib]
theorem const (μ : Law I) (a : ℚ) : μ.ev (fun _ => a) = a := by
  rw [Law.ev,←sum_mul,μ.unit,one_mul]
theorem mul (μ : Law I) (a : ℚ) (f : I → ℚ) :
    μ.ev (fun i => a * f i) = a * μ.ev f := by
  unfold Law.ev
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
theorem div (μ : Law I) (f : I → ℚ) (a : ℚ) :
    μ.ev (fun i => f i / a) = μ.ev f / a := by
  simp only [Law.ev,mul_div_assoc',sum_div]

def variance (μ : Law I) (x : I → ℚ) := μ.ev (fun i => (x i - μ.ev x)^2)

theorem centered (μ : Law I) (x : I → ℚ) (s : ℚ) :
    μ.ev (fun i => (x i - μ.ev x + s)^2) = variance μ x + s^2 := by
  have h : (fun i => (x i - μ.ev x + s)^2) =
      (fun i => (x i - μ.ev x)^2 + (2*s)*(x i - μ.ev x) + s^2) := by
    funext i; ring
  rw [h,add,add,mul,sub,const,const]
  unfold variance
  ring

-- Padding by a constant preserves the central variance even if the mean is small.
theorem point {x u c d : ℚ} (hu : 0 ≤ u) (hd : 0 < d) :
    max c x ≤ c + (x+u-c+d)^2/(4*d) := by
  apply max_le
  · exact le_add_of_nonneg_right (by positivity)
  · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (x+u-c-d),mul_nonneg hu hd.le]

theorem majorize (μ : Law I) (mx x y : I → ℚ) (c d m : ℚ)
    (hd : 0 < d) (hm : μ.ev x ≤ m) (h : ∀ i, mx i ≤ max c (x i) + y i) :
    μ.ev mx ≤ c + (variance μ x + (m-c+d)^2)/(4*d) + μ.ev y := by
  have est (i : I) : mx i ≤ c + (x i - μ.ev x + (m-c+d))^2/(4*d) + y i := by
    apply (h i).trans
    apply add_le_add _ le_rfl
    rw [show x i - μ.ev x + (m-c+d) = x i + (m-μ.ev x)-c+d by ring]
    exact point (sub_nonneg.mpr hm) hd
  apply (mono μ est).trans
  rw [add,add,const,div,centered]

-- x is already scaled by acceptance. y pays for excluded mass and the firewall.
def extras (r : Raw) := acc*r.path (D .equal) + acc*r.muHi + r.fire
def scatter (r : Raw) := acc^2*(r.off+r.muLo^2/10^6)
structure Moments (t : Tape I) (r : Raw) (x y : I → ℚ) : Prop where
  positive : 0 ≤ r.muLo
  cover : ∀ i, t.mx i ≤ max Alt131.c (x i) + y i
  first : t.ev x ≤ acc*(r.muLo-r.heavyM)
  second : variance t.toLaw x + 4*D .equal*t.ev y ≤ scatter r + 4*D .equal*extras r

theorem meanBound (t : Tape I) (r : Raw) (x y : I → ℚ) (h : Moments t r x y)
    (w : Row) (ready : Flex.Ready w r) :
    t.ev t.mx ≤ total (Flex.pad w r) .equal := by
  let u := Flex.pad w r
  have ha : 0 < acc := by decide +kernel
  have hd : 0 < D .equal := ready.2.2.2.1
  have hm : t.ev x ≤ acc*(u.muLo-u.heavyM) :=
    h.first.trans (mul_le_mul_of_nonneg_left (sub_le_sub ready.1 le_rfl) ha.le)
  have sq := pow_le_pow_left₀ h.positive ready.1 2
  have hv : scatter r ≤ scatter u := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right sq (by norm_num))) (sq_nonneg _)
  have b : variance t.toLaw x + 4*D .equal*t.ev y ≤ scatter u + 4*D .equal*extras u :=
    h.second.trans (add_le_add hv le_rfl)
  apply (majorize t.toLaw t.mx x y Alt131.c (D .equal) _ hd hm h.cover).trans
  change Alt131.c + (variance t.toLaw x + (delta u .equal)^2)/(4*D .equal) + t.ev y ≤
    Alt131.c + (scatter u + (delta u .equal)^2)/(4*D .equal) +
      acc*u.path (D .equal) + acc*u.muHi + u.fire
  unfold extras at b
  field_simp
  linarith only [b]
#print axioms meanBound
end
end Short2755.Primary.RootGame
