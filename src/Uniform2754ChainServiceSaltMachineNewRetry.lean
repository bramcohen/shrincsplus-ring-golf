import Uniform2754ChainServiceNewRerun

/- Pointwise attempts all use the same actual tape. Weight the next state by
   its observed prefix, without conditioning on outcomes of zero mass. -/
namespace Uniform2753.Service.Tariff
open Uniform2754.Calls Uniform2754.Calls.Retry Finset BigOperators
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option Elab.async false

structure Access (H X : Type) where
  ready : ℕ → ℕ → H → X → Prop
  free : ℕ → ℕ → H → X → X → Prop

namespace Access
variable {H X Ω : Type}

inductive Next (j : ℕ) : Frame H → ℕ → H → Prop
  | skip (h : H) : Next j (.skip h) j h
  | fresh (w : Width) (c : ℕ) (h : H) : Next j (.fresh w ⟨c,some h⟩) (j+1) h
  | old (c : ℕ) (h : H) : Next j (.old ⟨c,some h⟩) (j+1) h

variable (a : Access H X) (step : ℕ → ℕ → H → X → Frame H)

def Moves : Prop :=
  ∀ n j h, j < 26 → ∀ x, a.ready (n+1) j h x →
    ∀ k g, Next j (step n j h x) k g →
      a.ready n k g x ∧ ∀ y, a.free n k g x y →
        a.free (n+1) j h x y ∧ step n j h y = step n j h x

def Prefix (n j : ℕ) (h : H) (W : X → ℝ) :=
  (∀ x, 0 ≤ W x) ∧ ∀ x, W x ≠ 0 →
    a.ready n j h x ∧ ∀ y, a.free n j h x y → W y = W x

variable [Fintype X]

def frozen (j : ℕ) (f : Frame H) :=
  f.pay (fun _ => Uq j) (fun _ => Uq (j+1))

def Paid : Prop :=
  ∀ n j h, j < 26 → ∀ W : X → ℝ, a.Prefix (n+1) j h W →
    R * (𝔼 x, W x * frozen j (step n j h x)) ≤ (𝔼 x,W x) * (Uq j:ℝ)

variable [Fintype Ω] [Nonempty Ω]

/-- Invariance on the positive support suffices. Centering at the largest
observable avoids a reverse reachability hypothesis off the support. -/
theorem conditioned (refresh : X → Ω → X)
    (preserves : ∀ G : X → ℝ, (𝔼 x,𝔼 o,G (refresh x o)) = 𝔼 x,G x)
    (W : X → ℝ) (mon : ∀ x o, W x ≤ W (refresh x o)) (G : X → ℝ) :
    (𝔼 x,W x * G x) ≤ 𝔼 x, W x * 𝔼 o,G (refresh x o) := by
  obtain ⟨C,hC⟩ := (Set.finite_range G).bddAbove
  have lim (x : X) : G x ≤ C := hC (Set.mem_range_self x)
  have z : (𝔼 x,𝔼 o,W x * (C - G (refresh x o))) ≤
      𝔼 x,𝔼 o, W (refresh x o) * (C - G (refresh x o)) :=
    expect_le_expect fun x _ => expect_le_expect fun o _ =>
      mul_le_mul_of_nonneg_right (mon x o) (sub_nonneg.mpr (lim _))
  rw [preserves (fun x => W x * (C - G x))] at z
  simp only [mul_sub,expect_sub_distrib,Fintype.expect_const,← mul_expect] at z
  exact (sub_le_sub_iff_left _).mp z

theorem resample (refresh : ℕ → ℕ → H → X → Ω → X)
    (preserves : ∀ n j h, j < 26 → ∀ G : X → ℝ,
      (𝔼 x,𝔼 o,G (refresh n j h x o)) = 𝔼 x,G x)
    (unlocked : ∀ n j h, j < 26 → ∀ x, a.ready (n+1) j h x → ∀ o,
      a.free (n+1) j h x (refresh n j h x o))
    (law : ∀ n j h, j < 26 → ∀ x, a.ready (n+1) j h x →
        Tariff.Law (fun o => step n j h (refresh n j h x o)) j) : a.Paid step := by
  intro n j h hj W ok
  have mon (x : X) (o : Ω) : W x ≤ W (refresh n j h x o) := by
    by_cases e : W x = 0
    · exact e.trans_le (ok.1 _)
    have c := ok.2 x e
    exact (c.2 _ (unlocked n j h hj x c.1 o)).symm.le
  refine (mul_le_mul_of_nonneg_left (conditioned _ (preserves n j h hj)
    W mon (fun x => frozen j (step n j h x))) (zero_le_one.trans rate_one)).trans ?_
  rw [mul_expect,expect_mul]
  refine expect_le_expect fun x _ => ?_
  by_cases e : W x = 0
  · simp only [e,zero_mul,mul_zero,le_refl]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((law n j h hj x (ok.2 x e).1).bound hj (v := fun _ => Uq j)
      (u := fun _ => Uq (j+1)) (fun _ => le_rfl) (fun _ => le_rfl)) (ok.1 x)

def bill : ℕ → ℕ → H → X → ℝ
  | 0, _, _, _ => 1
  | n+1,j,h,x =>
    if j < 26 then
      R * (step n j h x).pay (fun g => bill n j g x) (fun g => bill n (j+1) g x)
    else 1

def cell (t : X → Frame H) (W : X → ℝ) (f : Frame H) (x : X) :=
  if t x = f then W x else 0

theorem parts (t : X → Frame H) (W : X → ℝ) (G : Frame H → X → ℝ) :
    (𝔼 x, W x * G (t x) x) = ∑ f ∈ univ.image t, 𝔼 x, cell t W f x * G f x := by
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (t x) (mem_image_of_mem t (mem_univ x))]
  · simp [cell]
  · intro f _ ne
    simp only [cell,if_neg (Ne.symm ne),zero_mul]

theorem descend (safe : a.Moves step) {n j : ℕ} {h : H} {W : X → ℝ}
    (hj : j < 26) (ok : a.Prefix (n+1) j h W)
    {f : Frame H} {k : ℕ} {g : H} (go : Next j f k g) :
    a.Prefix n k g (cell (step n j h) W f) := by
  constructor
  · intro x; unfold cell; split
    · exact ok.1 _
    · exact le_rfl
  intro x nz
  by_cases h1 : step n j h x = f
  · rw [cell,if_pos h1] at nz
    obtain ⟨r,b⟩ := ok.2 x nz
    obtain ⟨yes,hp⟩ := safe n j h hj x r k g (h1.symm ▸ go)
    refine ⟨yes,fun y hy => ?_⟩
    obtain ⟨u,v⟩ := hp y hy
    rw [cell,cell,v,b y u]
  · exact (nz (if_neg h1)).elim

theorem cont {k : ℕ} (g : H) (G : H → X → ℝ) (W : X → ℝ) (c : ℕ)
    (ih : (𝔼 x,W x * G g x) ≤ (𝔼 x, W x) * (Uq k:ℝ)) :
    (𝔼 x,W x * (R^c * G g x)) ≤ 𝔼 x,W x * (R^c * (Uq k:ℝ)) := by
  simp only [mul_left_comm _ (R^c),←mul_expect,←expect_mul]
  exact mul_le_mul_of_nonneg_left ih (pow_nonneg (zero_le_one.trans rate_one) _)

theorem estimate (safe : a.Moves step) (pay : a.Paid step)
    (n j : ℕ) (h : H) (hj : j ≤ 26) (W : X → ℝ) (ok : a.Prefix n j h W) :
    (𝔼 x,W x * bill step n j h x) ≤ (𝔼 x,W x) * (Uq j:ℝ) := by
  have base (j : ℕ) (hj : j ≤ 26) (W : X → ℝ) (nn : ∀ x, 0 ≤ W x) : (𝔼 x,W x * 1) ≤ (𝔼 x,W x) * (Uq j:ℝ) := by
    rw [← expect_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast signs.2.1 _ hj)
      (expect_nonneg fun x _ => nn x)
  induction n generalizing j h W with
  | zero => exact base j hj W ok.1
  | succ n ih =>
    by_cases lt : j < 26
    · simp only [bill,if_pos lt,mul_left_comm _ R,← mul_expect]
      refine le_trans ?_ (pay n j h lt W ok)
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans rate_one)
      let t := step n j h
      let G (f : Frame H) (x : X) :=
        f.pay (fun g => bill step n j g x) (fun g => bill step n (j+1) g x)
      change (𝔼 x,W x * G (t x) x) ≤ 𝔼 x,W x * frozen j (t x)
      rw [parts t W G,parts t W (fun f _ => frozen j f)]
      refine sum_le_sum fun f _ => ?_
      let V := cell t W f
      have use (k g) (go : Next j f k g) (lk : k ≤ 26) :
          (𝔼 x,V x * bill step n k g x) ≤ (𝔼 x,V x) * (Uq k:ℝ) := by
        have fit := a.descend step safe lt ok go
        exact ih k g lk V fit
      cases f with
      | skip g =>
        have z := use j g (.skip g) hj
        rw [expect_mul] at z
        exact z
      | fresh w a =>
        rcases a with ⟨c,_|g⟩
        · exact le_rfl
        · exact cont g (bill step n (j+1)) _ c (use _ g (.fresh w c g) lt)
      | old a =>
        rcases a with ⟨c,_|g⟩
        · exact le_rfl
        · exact cont g (bill step n (j+1)) _ c (use _ g (.old c g) lt)
    · simpa only [bill,if_neg lt] using base j hj W ok.1

theorem upper [Nonempty X] (safe : a.Moves step) (pay : a.Paid step)
    (n : ℕ) (h : H) (ready : ∀ x, a.ready n 0 h x) :
    (𝔼 x,bill step n 0 h x) ≤ (Uq 0:ℝ) := by
  have ok : a.Prefix n 0 h (fun _ => 1) :=
    ⟨fun _ => zero_le_one,fun x _ => ⟨ready x,fun _ _ => rfl⟩⟩
  simpa only [one_mul,Fintype.expect_const] using a.estimate step safe pay n 0 h (by decide) _ ok

theorem remaining [Nonempty X] (safe : a.Moves step) (pay : a.Paid step)
    (n : ℕ) (h : H) (ready : ∀ x, a.ready n 0 h x) :
    R * (𝔼 x,bill step n 0 h x) ≤ R ^ (3349785:ℕ) := by
  have p := zero_lt_one.trans_le rate_one
  refine (mul_le_mul_of_nonneg_left (a.upper step safe pay n h ready) p.le).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos p (395211:ℕ))
  rw [← mul_assoc,← pow_add]
  have hU : 0 ≤ (Uq 0 : ℝ) := by exact_mod_cast zero_le_one.trans (signs.2.1 0 (by decide))
  have hz : R^(395211:ℕ) ≤ (z 0 : ℝ) := row_bound 0 (by decide)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hz Alias29.Signing.rate_le p.le
    ((pow_nonneg p.le _).trans hz)) hU).trans ?_
  refine le_trans (b := (2:ℝ)^16) (by exact_mod_cast moment_lt.le) ?_
  rw [R,Alias29.Signing.rate_pow,← Real.rpow_natCast (2:ℝ) 16]
  norm_num [Alt131.BUDGET_SIGN]

#print axioms resample
#print axioms remaining
end Access
end
end Uniform2753.Service.Tariff
