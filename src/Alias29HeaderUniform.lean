import Alias29HeaderAll
namespace Alias29.Header.Price
open Finset
noncomputable section
set_option maxHeartbeats 1200000

def flip (x : ℕ) := x/2*2 + (1-x%2)
theorem inv (x : ℕ) : flip (flip x) = x := by unfold flip;omega
theorem below {x m : ℕ} (h : x < m*2) : flip x < m*2 := by unfold flip;omega

theorem occupancy {N m a : ℕ} (hN : 0 < N) (h : N = (2048*m)*a)
    (f : ℕ → ℕ) (hi : Function.Injective f)
    (hf : ∀ x < 2048*m, f x < 2048*m) (z : ℕ) :
    (∑ _i ∈ (univ : Finset (Fin N)).filter (fun i => (f (i.val/a))%2049 = z),
        (1:ℝ)/N) ≤ 1/2048 := by
  let S := (univ : Finset (Fin N)).filter fun i => (f (i.val/a))%2049 = z
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.mul_zero] at h;omega)
  have hc : S.card ≤ m*a := by
    refine le_trans (b:=(range m ×ˢ range a).card) ?_ (by rw [card_product,card_range,card_range])
    apply card_le_card_of_injOn (fun i => ((f (i.val/a))/2049, i.val%a))
    · intro i _
      have hx : i.val/a < 2048*m := (Nat.div_lt_iff_lt_mul ha).mpr (h ▸ i.isLt)
      have := hf _ hx
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (Nat.mod_lt _ ha)⟩
    · intro i h1 j h2 e
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      simp only [Prod.mk.injEq] at e
      have eq : i.val/a = j.val/a := hi (by omega)
      have a1 := Nat.mod_add_div i.val a
      have a2 := Nat.mod_add_div j.val a
      rw [eq] at a1
      exact Fin.ext (by omega)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast (show S.card*2048 ≤ N by rw [Nat.mul_assoc] at h;omega)

def volume (u : ℕ) := u*2^17
def uniform {u : ℕ} (o : Fin u) : Draw (Fin (volume u)) where
  p _ := 1/(volume u:ℝ)
  ok := univ.filter fun i => i.val/2^17 ≠ o.val
  visit i j := (i.val / 2^(16-j))%2049
  emit i j := (flip (i.val / 2^(16-j)))%2049

theorem avoidMass {u : ℕ} (o : Fin u) : mass (uniform o).p (uniform o).ok ≤ (((u-1:ℕ):ℝ)/u) := by
  have hp : 0 < u := Nat.zero_lt_of_lt o.isLt
  have hh : 0 < volume u := by unfold volume; positivity
  let bad := univ \ (uniform o).ok
  have hb : 2^17 ≤ bad.card := by
    refine le_trans (b:=(range (2^17)).card) (by rw [card_range]) ?_
    have inj : ∀ i : Fin (2^17), o.val*2^17+i.val < volume u := by
      intro i; unfold volume; omega
    let g : Fin (2^17) → Fin (volume u) := fun i => ⟨_,inj i⟩
    have hu : Function.Injective g := by
      intro i j e
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
    have h : univ.image g ⊆ bad := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      simp [bad,uniform,g]
      omega
    rw [card_range,← Fintype.card_fin (2^17),← card_univ,← card_image_of_injective _ hu]
    exact card_le_card h
  have h' := card_sdiff_of_subset (subset_univ (uniform o).ok)
  rw [card_univ,Fintype.card_fin] at h'
  change bad.card = volume u - (uniform o).ok.card at h'
  have hv : volume u = u*2^17 := rfl
  have he : (uniform o).ok.card ≤ (u-1)*2^17 := by omega
  unfold mass
  change (∑ _i ∈ (uniform o).ok, (1:ℝ)/volume u) ≤ _
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by positivity : (0:ℝ) ≤ volume u)).trans_eq ?_
  unfold volume; rw [Nat.cast_mul,Nat.cast_mul]
  field_simp
theorem uniformLaw {u q : ℕ} (s : Stream q) (o : Fin u)
    (hu : u=16 ∨ u=32 ∨ u=64) (hr : Rooted s u) : Law s (uniform o) u := by
  have hn : 0 < volume u := by unfold volume; exact Nat.mul_pos (by omega) (by decide)
  have hv (j : ℕ) (hj : j ≤ 16) : volume u = 2^j*(2*u)*2^(16-j) := by
    unfold volume
    rw [show 17=j+(16-j)+1 by omega,Nat.pow_succ,Nat.pow_add]
    ring
  constructor
  · intro i; simp [uniform]
  · change (∑ _i : Fin (volume u), (1:ℝ)/volume u) = 1
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_div_assoc,mul_one,
      div_self (by positivity)]
  · exact avoidMass o
  · intro j hj hj' c hc
    have e : (2^j*(2*u) ≤ 1024) ∨ 2048 ∣ 2^j*(2*u) := by
      interval_cases j <;> rcases hu with rfl|rfl|rfl <;> decide
    rcases e with h|⟨m,hm⟩
    · have hb := Nat.mul_le_mul_left (2^j) hr.1
      rw [Nat.mul_succ] at hb
      have hm : 1024 ≤ key s j c := by unfold key; omega
      have hem : (univ : Finset (Fin (volume u))).filter
          (fun i => (uniform o).visit i j = key s j c) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have hl : i.val / 2^(16-j) < 2^j*(2*u) :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr (lt_of_lt_of_eq i.isLt (hv j (by omega)))
        have k := (mem_filter.mp hi).2
        change (i.val/2^(16-j))%2049 = key s j c at k
        rw [Nat.mod_eq_of_lt (by omega : i.val / 2^(16-j)<2049)] at k; omega
      rw [mass,hem,sum_empty];norm_num
    · have hh := hv j (by omega)
      rw [hm] at hh
      exact occupancy hn hh id Function.injective_id (fun _ h => h) _
  · intro k hk z
    let j := 11+(k+1)
    have ha : 2048 ∣ 2^j*(2*u) := dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (show 11 ≤ j by unfold j; omega)) _
    obtain ⟨m,hm⟩ := ha
    have hh := hv j (by unfold j; omega)
    rw [hm] at hh
    exact occupancy hn hh flip (Function.LeftInverse.injective inv) (fun x hx => by
      have h0 : 2048*m=1024*m*2 := by omega
      rw [h0] at hx ⊢
      exact below hx) z
  · intro i k _
    exact Nat.mod_lt _ (by decide)

theorem sampled {q : ℕ} (k : Fin 3) (z : ℕ) (o : Fin (16*2^k.val))
    (S : Finset (Fin q → Fin (volume (16*2^k.val))))
    (hs : ∀ v ∈ S, ∃ s : Stream q,
      Rooted s (16*2^k.val) ∧ s.z=z ∧ aligned s (uniform o) s v) (hq : q ≤ 98) :
    (∑ v ∈ S, iid (uniform o).p v) ≤ (ticket q k:ℝ)/2^200 := by
  apply header k z (uniform o) (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)) S _ hq
  intro v hv
  obtain ⟨s,hr,hz,he⟩ := hs v hv
  have hu : 16*2^k.val=16 ∨ 16*2^k.val=32 ∨ 16*2^k.val=64 := by
    rcases k with ⟨j,hj⟩; interval_cases j <;> norm_num
  exact ⟨s,hr,hz,uniformLaw s o hu hr,he⟩
#print axioms sampled
end
end Alias29.Header.Price

-- rss41004
