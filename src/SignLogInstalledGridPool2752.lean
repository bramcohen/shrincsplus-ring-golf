import SignLogInstalledGridPhysical2752

/-! An explicit uniform population with independent ordinary assignment,
coin tickets and spare randomness. All raw preimages retain multiplicity. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset
open _root_.Alias29.U2752
open _root_.Alias29.U2754.Images (RawTable gather request unpackCoefficients install layouts_card layouts)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000


variable {X : Type} [Fintype X]

def scale (w : X → ℚ) := ∏ x, (w x).den

def copies (w : X → ℚ) (x : X) :=
  (w x).num.toNat * (scale w / (w x).den)

abbrev Tickets (w : X → ℚ) := Σ x, Fin (copies w x)

theorem copies_cast (w : X → ℚ) (nn : ∀ x, 0 ≤ w x) (x : X) :
    (copies w x : ℚ) = w x * scale w := by
  have dv : (w x).den ∣ scale w := dvd_prod_of_mem (fun t => (w t).den) (mem_univ x)
  have num : ((w x).num.toNat : ℚ) = ((w x).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (nn x))
  unfold copies
  obtain ⟨m,hm⟩ := dv
  rw [hm, Nat.mul_div_cancel_left _ (w x).den_pos, Nat.cast_mul, num, Nat.cast_mul,
    ← mul_assoc, Rat.mul_den_eq_num]

theorem tickets_card (w : X → ℚ) (nn : ∀ x, 0 ≤ w x) (one : ∑ x, w x = 1) :
    Fintype.card (Tickets w) = scale w := by
  apply Nat.cast_injective (R := ℚ)
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_fin, copies_cast w nn, ← sum_mul, one, one_mul]

theorem tickets_pos (w : X → ℚ) (nn : ∀ x, 0 ≤ w x) (one : ∑ x, w x = 1) :
    Nonempty (Tickets w) := by
  apply Fintype.card_pos_iff.mp
  rw [tickets_card w nn one]
  exact prod_pos fun i _ => (w i).den_pos

theorem tickets_mean (w : X → ℚ) (nn : ∀ x, 0 ≤ w x) (one : ∑ x, w x = 1) (f : X → ℚ) :
    (𝔼 t : Tickets w, f t.1) = ∑ x, w x * f x := by
  have hp : (scale w : ℚ) ≠ 0 := by
    have h : 0 < scale w := prod_pos fun i _ => (w i).den_pos
    exact_mod_cast h.ne'
  rw [Fintype.expect_eq_sum_div_card, tickets_card w nn one, Fintype.sum_sigma]
  apply (div_eq_iff hp).mpr
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, copies_cast w nn]
  ring

variable {A L : Type} [Fintype A] [DecidableEq L]

def rawMass (l : A → L) (r : A) : ℚ :=
  1 / ((univ.filter (fun a => l a = l r)).card : ℚ) / (univ.image l).card

private theorem splitDiv {Y : Type} (s : Finset Y) (g : Y → ℚ) (d : ℚ) :
    (∑ x ∈ s, g x) / d = ∑ x ∈ s, g x / d := by
  simp only [div_eq_mul_inv, sum_mul]

theorem raw_mean (l : A → L) (f : A → ℚ) :
    ∑ r, rawMass l r * f r =
    (∑ b ∈ univ.image l, 𝔼 r ∈ univ.filter (fun a => l a = b), f r) /
      (univ.image l).card := by
  have h : ∀ r ∈ univ, l r ∈ univ.image l := fun r hr => mem_image_of_mem l hr
  rw [← sum_fiberwise_of_maps_to h, splitDiv]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.expect_eq_sum_div_card, splitDiv, splitDiv]
  refine sum_congr rfl fun r hr => ?_
  unfold rawMass
  rw [(mem_filter.mp hr).2]
  ring

theorem raw_one [Nonempty A] (l : A → L) : ∑ r, rawMass l r = 1 := by
  have h := raw_mean l (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have pos : (univ.image l).Nonempty := univ_nonempty.image l
  have small (b) (hb : b ∈ univ.image l) :
      (𝔼 _r ∈ univ.filter (fun a => l a = b), (1 : ℚ)) = 1 := by
    obtain ⟨a,ha,e⟩ := mem_image.mp hb
    have ne : (univ.filter (fun a => l a = b)).Nonempty := ⟨a, mem_filter.mpr ⟨ha,e⟩⟩
    rw [Finset.expect_eq_sum_div_card, sum_const, nsmul_eq_mul, mul_one, div_self]
    exact_mod_cast (card_pos.mpr ne).ne'
  rw [sum_congr rfl small, sum_const, nsmul_eq_mul, mul_one, div_self]
  exact_mod_cast (card_pos.mpr pos).ne'

theorem prodMean {Y : Type} [Fintype Y] (f : X × Y → ℚ) :
    (𝔼 u, f u) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

theorem ignoreMean [Nonempty X] (v : ℚ) : (𝔼 _ : X, v) = v := by
  rw [Fintype.expect_eq_sum_div_card, sum_const, card_univ, nsmul_eq_mul]
  have hp : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  exact mul_div_cancel_left₀ v hp

theorem raw_nn (l : A → L) (r : A) : 0 ≤ rawMass l r := by
  unfold rawMass
  positivity

abbrev Population (l : A → L) {I : Type} [Fintype I] (wt : I → ℚ) (Z E : Type) :=
  Tickets (rawMass l) × Z × Tickets wt × E

variable {I Z E : Type} [Fintype I] (l : A → L) (wt : I → ℚ)
  (nn : ∀ i, 0 ≤ wt i) (one : ∑ i, wt i = 1)

include nn one in
theorem population_nonempty [Nonempty A] [Nonempty Z] [Nonempty E] :
    Nonempty (Population l wt Z E) := by
  have := tickets_pos _ (raw_nn l) (raw_one l)
  have := tickets_pos wt nn one
  unfold Population
  infer_instance

include nn one in
theorem population_mean [Fintype Z] [Fintype E] [Nonempty E] [Nonempty A]
    (f : A → Z → I → ℚ) :
    (𝔼 t : Population l wt Z E, f t.1.1 t.2.1 t.2.2.1.1) =
      (∑ b ∈ univ.image l, 𝔼 r ∈ univ.filter (fun a => l a = b),
        𝔼 z, ∑ i, wt i * f r z i) / (univ.image l).card := by
  rw [prodMean]
  refine Eq.trans ?_ ((tickets_mean _ (raw_nn l) (raw_one l)
    (fun r => 𝔼 z, ∑ i, wt i * f r z i)).trans (raw_mean l _))
  apply congrArg (fun g : Tickets (rawMass l) → ℚ => univ.expect g)
  funext r
  rw [prodMean]
  apply congrArg (fun g : Z → ℚ => univ.expect g)
  funext z
  rw [prodMean]
  simp only [ignoreMean]
  exact tickets_mean wt nn one (f r.1 z)

section Installed
variable (a : Adversary SignerLog.sub.sizes) (D : Finset Query) (R : Type)

abbrev Pool := Population unpackCoefficients (coinSample a).law.wt (Tables D) R

theorem pool_nonempty [Nonempty R] : Nonempty (Pool a D R) := by
  have : Nonempty RawTable := ⟨gather (fun _ => 0)⟩
  exact population_nonempty unpackCoefficients (coinSample a).law.wt
    (coinSample a).law.pos (coinSample a).law.unit

def privateTape (t : Pool a D R) : Coins := (coinSample a).out t.2.2.1.1

variable (σ : SecretKey → BitVec 128) (sites : ∀ sk j, request (σ sk) j ∈ D)

def source (sk : SecretKey) (t : Pool a D R) : Tables D :=
  install (σ sk) D (sites sk) t.1.1 t.2.1

theorem source_mean [Fintype R] [Nonempty R] (sk : SecretKey) (F : Tables D → Coins → ℚ) :
    (𝔼 t : Pool a D R, F (source a D R σ sites sk t) (privateTape a D R t)) =
      lawAt D σ sites sk (fun y => coinMean a (F y)) := by
  have : Nonempty RawTable := ⟨gather (fun _ => 0)⟩
  have h := population_mean (Z := Tables D) (E := R) unpackCoefficients
    (coinSample a).law.wt (coinSample a).law.pos (coinSample a).law.unit
    (fun r z i => F (install (σ sk) D (sites sk) r z) ((coinSample a).out i))
  unfold lawAt
  rw [← layouts_card]
  exact h

#print axioms copies_cast
#print axioms tickets_card
#print axioms tickets_pos
#print axioms tickets_mean
#print axioms raw_mean
#print axioms raw_one
#print axioms population_mean
#print axioms pool_nonempty
#print axioms source_mean
end Installed
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
