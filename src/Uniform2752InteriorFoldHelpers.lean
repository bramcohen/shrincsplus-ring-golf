import Alias29ExternalEvent
import Uniform2752SpillTail

/-!
# The helper sets, the count limits `A` and the four marginals of InteriorFold

InteriorFold plan §2 (`docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md`) and First §8
(`docs/reduction/Uniform2754WorkerThreeEarlyFirst.md`).  For a target ticket `r` and a helper
ticket `x` at width `u = 16·2^k`:

* `B₁`: `x` sits at the target's site at turn 0 (a centre at 0);
* `B₂`: the same at turn 4;
* `B₃ b`: the same at turn `8 + 4b`, `b < 10`;
* `B₄ b`: `x` arrives to the target in the four-turn block `b < 11`: at some turn `t` of the block
  it sits at `A_t = w_t + 1024 + b_t` (mod 2049) and takes the opposite bit, so that it enters the
  target's next site (First §2).

`A k n a r` says that none of the four counts reaches its limit (34, 19, 13, 15 helpers), so
`cover` holds by definition (`cover`).  `A` is an arbitrary event as far as the rest of the chain is
concerned: it enters only through the split `D ⊆ (D ∧ A) ∪ ¬A` (`union_split`, `notA_spill`), so
any `A` with the marginals and cover below is usable wherever `security_inputs` is consumed.

The marginals (`h₁`…`h₄`): the site of `x` at turn `t` is `(2^t·o + R) mod 2049`, with `o` its
owner and `R < 2^t` its first `t` turn bits read backwards (`site_eq`).  The pairs `(o, R)` run once
each over `[0, 2^t·u)`, so a site is hit by at most `⌊2^t u / 2049⌋ + 1` of them.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold.Helpers

/-! ### Sites -/

/-- The first `t` bits of `m`, read backwards. -/
def revN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, m => 2 * revN t m + m / 2^t % 2

theorem revN_lt (t m : ℕ) : revN t m < 2^t := by
  induction t with
  | zero => simp [revN]
  | succ t ih =>
    rw [revN, pow_succ]
    have := Nat.mod_lt (m / 2^t) (show 0 < 2 by norm_num)
    omega

theorem revN_mod (t m : ℕ) : revN t (m % 2^t) = revN t m := by
  suffices h : ∀ s ≤ t, revN s (m % 2^t) = revN s m from h t le_rfl
  intro s hs
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [revN, revN, ih (by omega)]
    congr 1
    have hst : 2^s ∣ 2^t := pow_dvd_pow 2 (by omega)
    have h2 : 2^(s+1) ∣ 2^t := pow_dvd_pow 2 hs
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self m, ← pow_succ,
      Nat.mod_mod_of_dvd _ h2]

theorem revN_inj (t : ℕ) {m m' : ℕ} (h : revN t m = revN t m') : m % 2^t = m' % 2^t := by
  induction t with
  | zero => simp [Nat.mod_one]
  | succ t ih =>
    rw [revN, revN] at h
    have b := Nat.mod_lt (m / 2^t) (show 0 < 2 by norm_num)
    have b' := Nat.mod_lt (m' / 2^t) (show 0 < 2 by norm_num)
    have e1 : revN t m = revN t m' := by omega
    have e2 : m / 2^t % 2 = m' / 2^t % 2 := by omega
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih e1, e2]

/-- The site of ticket `x` at turn `t`, at width index `k`. -/
def site (k : Fin 3) (x : Ticket) (t : ℕ) : ℕ := ((Event.path k x).site t).val

theorem turn_eq (x : Ticket) (j : ℕ) : (Event.turn x j).toNat = x.1.2.val / 2^j % 2 := by
  unfold Event.turn
  have := Nat.mod_lt (x.1.2.val / 2^j) (show 0 < 2 by norm_num)
  by_cases h : x.1.2.val / 2^j % 2 = 1
  · simp [h]
  · simp [h]; omega

theorem owner_lt (k : Fin 3) (x : Ticket) : (Event.owner k x).val < 16 * 2^k.val :=
  (Event.owner k x).isLt

theorem width_le (k : Fin 3) : 16 * 2^k.val ≤ 64 := by fin_cases k <;> decide

theorem site_eq (k : Fin 3) (x : Ticket) (t : ℕ) :
    site k x t = (2^t * (Event.owner k x).val + revN t x.1.2.val) % 2049 := by
  induction t with
  | zero =>
    have := owner_lt k x
    have := width_le k
    simp only [site, revN, pow_zero, one_mul, add_zero]
    show (Event.owner k x).val = _
    rw [Nat.mod_eq_of_lt (by omega)]
  | succ t ih =>
    have e : site k x (t+1) = (2 * site k x t + (Event.turn x t).toNat) % 2049 := rfl
    rw [e, ih, turn_eq, revN, pow_succ 2 t]
    have : 2^t * 2 * (Event.owner k x).val + (2 * revN t x.1.2.val + x.1.2.val / 2^t % 2) =
        2 * (2^t * (Event.owner k x).val + revN t x.1.2.val) + x.1.2.val / 2^t % 2 := by ring
    rw [this, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-! ### The helper sets and the count limits -/

/-- `A_t`: the site from which a helper with the opposite bit enters the target's next site. -/
def arrivalSite (k : Fin 3) (r : Ticket) (t : ℕ) : ℕ :=
  (site k r t + 1024 + (Event.turn r t).toNat) % 2049

/-- A helper arrives to the target from turn `t`. -/
def ArrivesAt (k : Fin 3) (r x : Ticket) (t : ℕ) : Prop :=
  site k x t = arrivalSite k r t ∧ Event.turn x t = !Event.turn r t

def B₁ (k : Fin 3) (n : ℕ) (r : Ticket) (_ : Fin n) : Finset Ticket :=
  univ.filter fun x => site k x 0 = site k r 0

def B₂ (k : Fin 3) (n : ℕ) (r : Ticket) (_ : Fin n) : Finset Ticket :=
  univ.filter fun x => site k x 4 = site k r 4

def B₃ (k : Fin 3) (n : ℕ) (r : Ticket) (b : Fin 10) (_ : Fin n) : Finset Ticket :=
  univ.filter fun x => site k x (8 + 4*b.val) = site k r (8 + 4*b.val)

def B₄ (k : Fin 3) (n : ℕ) (r : Ticket) (b : Fin 11) (_ : Fin n) : Finset Ticket :=
  (range 4).biUnion fun i => univ.filter fun x => ArrivesAt k r x (4*b.val + i)

/-- The count limits of First §8: fewer than 34 centres at 0, 19 at 4, 13 at each of 8, …, 44 and
15 arrivals in each block. -/
def A (k : Fin 3) (n : ℕ) (a : Bucket n) (r : Ticket) : Prop :=
  ¬ (34 ≤ (_root_.Uniform2752.Spill.hits (B₁ k n r) a).card ∨
    19 ≤ (_root_.Uniform2752.Spill.hits (B₂ k n r) a).card ∨
    (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ k n r b) a).card) ∨
    ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ k n r b) a).card)

theorem cover (k : Fin 3) (n : ℕ) (a : Bucket n) (r : Ticket) (h : ¬ A k n a r) :
    34 ≤ (_root_.Uniform2752.Spill.hits (B₁ k n r) a).card ∨
      19 ≤ (_root_.Uniform2752.Spill.hits (B₂ k n r) a).card ∨
      (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ k n r b) a).card) ∨
      ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ k n r b) a).card :=
  not_not.mp h

/-! ### Counting tickets -/

theorem sum_mod (f : ℕ → ℕ) (M : ℕ) : ∀ d, ∑ a ∈ range (d*M), f (a % M) = d * ∑ o ∈ range M, f o
  | 0 => by simp
  | d+1 => by
    rw [add_mul, one_mul, sum_range_add, sum_mod f M d, add_mul, one_mul]
    congr 1
    refine sum_congr rfl fun o ho => ?_
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp ho)]

theorem sum_pair (g : ℕ → ℕ) (N : ℕ) : ∀ u, ∑ n ∈ range (u*N), g n = ∑ o ∈ range u, ∑ l ∈ range N, g (N*o + l)
  | 0 => by simp
  | u+1 => by
    rw [add_mul, one_mul, sum_range_add, sum_pair g N u, sum_range_succ, Nat.mul_comm N u]

theorem sum_ticket (F : ℕ → ℕ → ℕ) :
    ∑ x : Ticket, F x.1.1.val x.1.2.val = 255^15 * ∑ a ∈ range 64, ∑ m ∈ range (2^46), F a m := by
  rw [Fintype.sum_prod_type]
  have c : ∀ r : _root_.Alias29.Digest.Route,
      ∑ _z : _root_.Alias29.Digest.Ranks, F r.1.val r.2.val = 255^15 * F r.1.val r.2.val := by
    intro r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fintype.sum_congr _ _ c, ← mul_sum]
  refine congrArg (fun z => 255^15 * z) ?_
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun a => ∑ m ∈ range (2^46), F a m)]
  refine Fintype.sum_congr _ _ fun a => ?_
  exact Fin.sum_univ_eq_sum_range (fun m => F a.val m) _

/-- The tickets with a property of their owner and first `t` turn bits. -/
theorem card_ticket (k : Fin 3) (t : ℕ) (ht : t ≤ 46) (P : ℕ → ℕ → Prop) :
    ((univ : Finset Ticket).filter fun x => P (Event.owner k x).val (x.1.2.val % 2^t)).card =
      255^15 * (64 / (16*2^k.val)) * 2^(46-t) *
        ∑ o ∈ range (16*2^k.val), ∑ l ∈ range (2^t), if P o l then 1 else 0 := by
  have hu : 64 / (16*2^k.val) * (16*2^k.val) = 64 := by fin_cases k <;> decide
  have hm : 2^(46-t) * 2^t = 2^46 := by rw [← pow_add]; congr 1; omega
  rw [card_filter]
  refine (sum_ticket (fun a m => if P (a % (16*2^k.val)) (m % 2^t) then 1 else 0)).trans ?_
  have inner : ∀ a, ∑ m ∈ range (2^46), (if P (a % (16*2^k.val)) (m % 2^t) then 1 else 0) =
      2^(46-t) * ∑ l ∈ range (2^t), if P (a % (16*2^k.val)) l then 1 else 0 := by
    intro a
    rw [← hm]
    exact sum_mod (fun l => if P (a % (16*2^k.val)) l then 1 else 0) _ _
  rw [sum_congr rfl (fun a _ => inner a), ← mul_sum]
  have outer := sum_mod (fun o => ∑ l ∈ range (2^t), if P o l then 1 else 0) (16*2^k.val)
    (64 / (16*2^k.val))
  rw [hu] at outer
  rw [outer]
  ring

/-! ### Sites hit by the owner–bit pairs -/

theorem window (M L s : ℕ) (hL : L ≤ 2049) :
    ∑ i ∈ range L, (if (M + i) % 2049 = s then 1 else 0) ≤ 1 := by
  rw [← card_filter]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [mem_filter, mem_range] at ha hb
  omega

theorem cnt_le (s : ℕ) (N : ℕ) : ∑ n ∈ range N, (if n % 2049 = s then 1 else 0) ≤ N / 2049 + 1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N < 2049
    · have w := window 0 N s h.le
      simp only [zero_add] at w
      rw [Nat.div_eq_of_lt h]
      omega
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 2049 := ⟨N - 2049, by omega⟩
      rw [sum_range_add]
      have h1 := ih M (by omega)
      have h2 := window M 2049 s le_rfl
      have : (M + 2049) / 2049 = M / 2049 + 1 := by omega
      omega

theorem cnt_zero (s N : ℕ) (h : N ≤ s) (hs : s < 2049) :
    ∑ n ∈ range N, (if n % 2049 = s then 1 else 0) = 0 := by
  refine sum_eq_zero fun n hn => if_neg ?_
  have := mem_range.mp hn
  omega

theorem sum_revN (t : ℕ) (g : ℕ → ℕ) :
    ∑ l ∈ range (2^t), g (revN t l) = ∑ l ∈ range (2^t), g l := by
  have inj : Set.InjOn (revN t) (range (2^t) : Set ℕ) := by
    intro a ha b hb e
    have := revN_inj t e
    rwa [Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)] at this
  have img : (range (2^t)).image (revN t) = range (2^t) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨l, -, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (revN_lt t l)
    · rw [card_image_of_injOn inj]
  rw [← sum_image (f := g) inj, img]

theorem site_count (u t s : ℕ) :
    ∑ o ∈ range u, ∑ l ∈ range (2^t), (if (2^t * o + revN t l) % 2049 = s then 1 else 0) =
      ∑ n ∈ range (u * 2^t), (if n % 2049 = s then 1 else 0) := by
  rw [sum_pair _ (2^t) u]
  refine sum_congr rfl fun o _ => ?_
  exact sum_revN t (fun l => if (2^t * o + l) % 2049 = s then 1 else 0)

/-- Tickets at a given site at turn `t`. -/
theorem centre_card (k : Fin 3) (t : ℕ) (ht : t ≤ 46) (s : ℕ) :
    ((univ : Finset Ticket).filter fun x => site k x t = s).card ≤
      255^15 * (64 / (16*2^k.val)) * 2^(46-t) * ((16*2^k.val) * 2^t / 2049 + 1) := by
  calc ((univ : Finset Ticket).filter fun x => site k x t = s).card
      = ((univ : Finset Ticket).filter fun x =>
          (fun o l => (2^t * o + revN t l) % 2049 = s) (Event.owner k x).val
            (x.1.2.val % 2^t)).card := by
        refine congrArg Finset.card (filter_congr fun x _ => ?_)
        beta_reduce
        rw [site_eq, revN_mod]
    _ = 255^15 * (64 / (16*2^k.val)) * 2^(46-t) *
          ∑ o ∈ range (16*2^k.val), ∑ l ∈ range (2^t),
            (if (2^t * o + revN t l) % 2049 = s then 1 else 0) := by
        convert card_ticket k t ht (fun o l => (2^t * o + revN t l) % 2049 = s)
    _ = 255^15 * (64 / (16*2^k.val)) * 2^(46-t) *
          ∑ n ∈ range ((16*2^k.val) * 2^t), (if n % 2049 = s then 1 else 0) := by
        rw [site_count]
    _ ≤ _ := Nat.mul_le_mul_left _ (cnt_le s _)

theorem bit_split (t A c : ℕ) (hc : c < 2) (o : ℕ) :
    ∑ l ∈ range (2^(t+1)),
        (if (2^t * o + revN t l) % 2049 = A ∧ l / 2^t % 2 = c then 1 else 0) =
      ∑ l ∈ range (2^t), (if (2^t * o + revN t l) % 2049 = A then 1 else 0) := by
  rw [pow_succ 2 t, Nat.mul_comm, sum_pair _ (2^t) 2, sum_range_succ, sum_range_succ, sum_range_zero,
    zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range.mp hl
  have r0 : revN t (2^t * 0 + l) = revN t l := by simp
  have r1 : revN t (2^t * 1 + l) = revN t l := by
    rw [← revN_mod, mul_one, Nat.add_mod_left, Nat.mod_eq_of_lt hl']
  have d0 : (2^t * 0 + l) / 2^t % 2 = 0 := by simp [Nat.div_eq_of_lt hl']
  have d1 : (2^t * 1 + l) / 2^t % 2 = 1 := by
    rw [mul_one, Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hl']
  rw [r0, r1, d0, d1]
  interval_cases c <;> simp

/-- Tickets arriving from turn `t`. -/
theorem arrive_card (k : Fin 3) (r : Ticket) (t : ℕ) (ht : t ≤ 45) :
    ((univ : Finset Ticket).filter fun x => ArrivesAt k r x t).card ≤
      255^15 * (64 / (16*2^k.val)) * 2^(46-(t+1)) *
        ∑ n ∈ range ((16*2^k.val) * 2^t), (if n % 2049 = arrivalSite k r t then 1 else 0) := by
  have hc : (!Event.turn r t).toNat < 2 := by cases Event.turn r t <;> decide
  calc ((univ : Finset Ticket).filter fun x => ArrivesAt k r x t).card
      = ((univ : Finset Ticket).filter fun x =>
          (fun o l => (2^t * o + revN t l) % 2049 = arrivalSite k r t ∧
            l / 2^t % 2 = (!Event.turn r t).toNat) (Event.owner k x).val
              (x.1.2.val % 2^(t+1))).card := by
        refine congrArg Finset.card (filter_congr fun x _ => ?_)
        beta_reduce
        have m1 : revN t (x.1.2.val % 2^(t+1)) = revN t x.1.2.val := by
          rw [← revN_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), revN_mod]
        have m2 : x.1.2.val % 2^(t+1) / 2^t % 2 = x.1.2.val / 2^t % 2 := by
          rw [Nat.mod_pow_succ]
          have := Nat.mod_lt (x.1.2.val / 2^t) (show 0 < 2 by norm_num)
          have := Nat.mod_lt x.1.2.val (show 0 < 2^t by positivity)
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos t), Nat.div_eq_of_lt this, zero_add,
            Nat.mod_mod]
        unfold ArrivesAt
        rw [site_eq, m1, m2, ← turn_eq]
        constructor
        · rintro ⟨a, b⟩
          exact ⟨a, by rw [b]⟩
        · rintro ⟨a, b⟩
          refine ⟨a, ?_⟩
          cases h1 : Event.turn x t <;> cases h2 : Event.turn r t <;> simp_all
    _ = 255^15 * (64 / (16*2^k.val)) * 2^(46-(t+1)) *
          ∑ o ∈ range (16*2^k.val), ∑ l ∈ range (2^(t+1)),
            (if (2^t * o + revN t l) % 2049 = arrivalSite k r t ∧
              l / 2^t % 2 = (!Event.turn r t).toNat then 1 else 0) := by
        convert card_ticket k (t+1) (by omega) (fun o l => (2^t * o + revN t l) % 2049 =
          arrivalSite k r t ∧ l / 2^t % 2 = (!Event.turn r t).toNat)
    _ ≤ _ := le_of_eq (by
        simp only [bit_split t _ _ hc]
        rw [site_count])

/-! ### The marginals -/

theorem card_T : Fintype.card Ticket = 64 * 2^46 * 255^15 := by
  simp [Fintype.card_prod, Fintype.card_fin]

theorem qle {a C d : ℕ} (hd : 0 < d) (h : a * d ≤ C) : (a : ℚ) ≤ (C : ℚ) * (1 / (d : ℚ)) := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [mul_one_div, le_div_iff₀ hd']
  exact_mod_cast h

theorem width_pow (k : Fin 3) (t : ℕ) : 16 * 2^k.val * 2^t = 2^(4 + k.val + t) := by
  rw [pow_add, pow_add]; norm_num

theorem site_lt (k : Fin 3) (r : Ticket) (t : ℕ) : site k r t < 16 * 2^k.val * 2^t := by
  rw [site_eq]
  have ho := owner_lt k r
  have hR := revN_lt t r.1.2.val
  have : 2^t * (Event.owner k r).val + revN t r.1.2.val < 2^t * (16 * 2^k.val) := by
    have : 2^t * ((Event.owner k r).val + 1) ≤ 2^t * (16 * 2^k.val) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, mul_one] at this
    omega
  calc _ ≤ 2^t * (Event.owner k r).val + revN t r.1.2.val := Nat.mod_le _ _
    _ < 2^t * (16 * 2^k.val) := this
    _ = _ := by ring

/-- How many owner–bit pairs can sit at an arrival site at turn `t`. -/
def arrCap (k : Fin 3) (t : ℕ) : ℕ :=
  if 16 * 2^k.val * 2^t ≤ 1024 then 0 else 16 * 2^k.val * 2^t / 2048

theorem cnt_arr (k : Fin 3) (r : Ticket) (t : ℕ) :
    ∑ n ∈ range (16 * 2^k.val * 2^t), (if n % 2049 = arrivalSite k r t then 1 else 0) ≤
      arrCap k t := by
  unfold arrCap
  split_ifs with h
  · have hs := site_lt k r t
    have hc : (Event.turn r t).toNat ≤ 1 := by cases Event.turn r t <;> decide
    have ha : arrivalSite k r t = site k r t + 1024 + (Event.turn r t).toNat := by
      unfold arrivalSite; rw [Nat.mod_eq_of_lt (by omega)]
    rw [cnt_zero _ _ (by omega) (by omega)]
  · have hd : 2048 ∣ 16 * 2^k.val * 2^t := by
      rw [width_pow]
      have : 11 ≤ 4 + k.val + t := by
        by_contra hlt
        apply h
        rw [width_pow]
        calc 2^(4 + k.val + t) ≤ 2^10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 1024 := by norm_num
      exact (show (2048 : ℕ) = 2^11 by norm_num) ▸ pow_dvd_pow 2 this
    obtain ⟨m, hm⟩ := hd
    have := cnt_le (arrivalSite k r t) (16 * 2^k.val * 2^t)
    rw [hm] at this h ⊢
    omega

theorem arrive_le (k : Fin 3) (r : Ticket) (t : ℕ) (ht : t ≤ 45) :
    ((univ : Finset Ticket).filter fun x => ArrivesAt k r x t).card ≤
      255^15 * (64 / (16*2^k.val)) * 2^(46-(t+1)) * arrCap k t :=
  (arrive_card k r t ht).trans (Nat.mul_le_mul_left _ (cnt_arr k r t))

theorem h₁ (k : Fin 3) (n : ℕ) (r : Ticket) (l : Fin n) :
    ((B₁ k n r l).card : ℚ) ≤ Fintype.card Ticket * (1 / ((16 * 2^k.val : ℕ) : ℚ)) := by
  refine qle (by positivity) ((Nat.mul_le_mul_right _ (centre_card k 0 (by norm_num) _)).trans ?_)
  rw [card_T]
  revert k; decide +kernel

theorem h₂ (k : Fin 3) (n : ℕ) (r : Ticket) (l : Fin n) :
    ((B₂ k n r l).card : ℚ) ≤ Fintype.card Ticket * (1 / (16 * ((16 * 2^k.val : ℕ) : ℚ))) := by
  have e : (16 * ((16 * 2^k.val : ℕ) : ℚ)) = ((16 * (16 * 2^k.val) : ℕ) : ℚ) := by push_cast; ring
  rw [e]
  refine qle (by positivity) ((Nat.mul_le_mul_right _ (centre_card k 4 (by norm_num) _)).trans ?_)
  rw [card_T]
  revert k; decide +kernel

theorem h₃ (k : Fin 3) (n : ℕ) (r : Ticket) (b : Fin 10) (l : Fin n) :
    ((B₃ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048) := by
  have e : (2048 : ℚ) = ((2048 : ℕ) : ℚ) := by norm_num
  rw [e]
  refine qle (by positivity) ((Nat.mul_le_mul_right _
    (centre_card k (8 + 4*b.val) (by omega) _)).trans ?_)
  rw [card_T]
  revert k b; decide +kernel

theorem h₄ (k : Fin 3) (n : ℕ) (r : Ticket) (b : Fin 11) (l : Fin n) :
    ((B₄ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024) := by
  have e : (1024 : ℚ) = ((1024 : ℕ) : ℚ) := by norm_num
  rw [e]
  refine qle (by positivity) ?_
  have hb := b.isLt
  have c := (card_biUnion_le : (B₄ k n r b l).card ≤ _)
  simp only [sum_range_succ, sum_range_zero, zero_add] at c
  have a0 := arrive_le k r (4*b.val + 0) (by omega)
  have a1 := arrive_le k r (4*b.val + 1) (by omega)
  have a2 := arrive_le k r (4*b.val + 2) (by omega)
  have a3 := arrive_le k r (4*b.val + 3) (by omega)
  refine (Nat.mul_le_mul_right _ (c.trans (add_le_add (add_le_add (add_le_add a0 a1) a2) a3))).trans ?_
  rw [card_T]
  clear a0 a1 a2 a3 c hb
  revert k b; decide +kernel

#print axioms cover
#print axioms h₁
#print axioms h₂
#print axioms h₃
#print axioms h₄

end InteriorFold.Helpers
end
end Short2755.Primary.RootGame.Alias29.Reentry
