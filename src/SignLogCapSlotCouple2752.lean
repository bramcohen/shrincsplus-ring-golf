import SignLogCapOrders2752
import SignLogOrderExtra2752

/-!
Adaptive fresh-query slot coupling and low-bit projections discharging `CapEvents` and reducing
`CapLocal` / `CapReached` on the nondraw query space `Z = (drawSplit h.draw).N → Ans`
(`docs/reduction/Uniform2754WorkerThreeLocalRows.md` §3.1 and
`docs/reduction/Uniform2754WorkerThreeLogCap2752.md` §4).

1. `coupleEquiv`: for any strictly causal adaptive query schedule
   `ask : Fin T → (Fin T → Ans) → Option Q` over a finite nondraw query domain `Q`, constructs
   an exact permutation `Equiv.Perm ((Q → Ans) × (Fin T → Ans))` whose second coordinate `ω`
   satisfies `ω t = z q` at every fresh query `FreshAt ask t ω q`, yielding `pr_coupled_le`.
2. `lowBits`, `ansSplit`, `slotSplit`, `slot_projected`: extracts the uniform low `b ≤ 256` bits
   of each slot in `Fin T → Ans` without evaluating large powers, supplying `Orders.Projected`,
   `Repeats`, `RepeatsCap`, `Join`, `Upper`, `miss124`, and `slot_bucket_le` (via
   `CapRowBounds.row_bucket_overflow_le`).
3. `owner_coupled_capEvents`, `ht0_coupled_capEvents`, `upper_unchanged_coupled_capEvents`:
   discharge `CapEvents i root ovf` directly on `Q → Ans` (in particular
   `Z = (drawSplit h.draw).N → Ans`) for all four rows `i : Fin 4` (including Owner `16/32/64`),
   together with `capLocal_of_events` and `capReached_of_events`.
-/

namespace Uniform2752.GiveUp.LogRows.Orders

open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Alias29.U2752.OfferClass (packet)
open Uniform2754.Calls.Digest (Stage)
open Uniform2754.Shortage (profile loss bill bill16 bill32 bill64)
open Uniform2752.SignRows (Stages)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.JoinTails (Fixed Site exponent)
open Uniform2752.CapRowBounds (Oold Ncap Lcap deltaCap enlargedShortCap CappedFirstPass
  rowMod rowChildCap label120 row_bucket_overflow_le loss_le_Lcap)
open DirectRows (strictHit matchOffer)
open ShrincsGolfCandidate.Match (pr pr_mono pr_or pr_exists pr_equiv pr_fst pr_snd cntS)
open Finset
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

/-! ### 1. Strictly causal adaptive query schedules and fresh-query slot coupling -/

/-- `ask t ω` depends only on slot answers strictly prior to `t`. -/
def Causal {T : ℕ} {Q : Type} (ask : Fin T → (Fin T → Ans) → Option Q) : Prop :=
  ∀ (t : Fin T) (ω₁ ω₂ : Fin T → Ans),
    (∀ s : Fin T, s.val < t.val → ω₁ s = ω₂ s) → ask t ω₁ = ask t ω₂

/-- At slot `t`, `ask` issues query `q` and no strictly earlier slot issued `q`. -/
def FreshAt {T : ℕ} {Q : Type} (ask : Fin T → (Fin T → Ans) → Option Q)
    (t : Fin T) (ω : Fin T → Ans) (q : Q) : Prop :=
  ask t ω = some q ∧ ∀ s : Fin T, s.val < t.val → ask s ω ≠ some q

/-- Single-step involution swapping `z q` and `pad t` whenever slot `t` issues a fresh query `q`. -/
def stepSwap {T : ℕ} {Q : Type} [DecidableEq Q]
    (ask : Fin T → (Fin T → Ans) → Option Q) (t : Fin T)
    (p : (Q → Ans) × (Fin T → Ans)) : (Q → Ans) × (Fin T → Ans) :=
  match ask t p.2 with
  | none => p
  | some q =>
    if ∀ s : Fin T, s.val < t.val → ask s p.2 ≠ some q then
      (Function.update p.1 q (p.2 t), Function.update p.2 t (p.1 q))
    else p

theorem stepSwap_lt {T : ℕ} {Q : Type} [DecidableEq Q]
    (ask : Fin T → (Fin T → Ans) → Option Q) (t : Fin T)
    (p : (Q → Ans) × (Fin T → Ans)) (s : Fin T) (hs : s.val < t.val) :
    (stepSwap ask t p).2 s = p.2 s := by
  have hne : s ≠ t := Fin.ne_of_lt hs
  unfold stepSwap
  cases ask t p.2 with
  | none => rfl
  | some q =>
    dsimp only
    split_ifs with hf
    · exact Function.update_of_ne hne (p.1 q) p.2
    · rfl

theorem stepSwap_ask_le {T : ℕ} {Q : Type} [DecidableEq Q]
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask) (t : Fin T)
    (p : (Q → Ans) × (Fin T → Ans)) (s : Fin T) (hs : s.val ≤ t.val) :
    ask s (stepSwap ask t p).2 = ask s p.2 :=
  hc s _ _ fun r hr => stepSwap_lt ask t p r (lt_of_lt_of_le hr hs)

theorem stepSwap_involutive {T : ℕ} {Q : Type} [DecidableEq Q]
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask) (t : Fin T) :
    Function.Involutive (stepSwap ask t) := by
  intro p
  have hat : ask t (stepSwap ask t p).2 = ask t p.2 := stepSwap_ask_le hc t p t le_rfl
  have hlt : ∀ s : Fin T, s.val < t.val → ask s (stepSwap ask t p).2 = ask s p.2 :=
    fun s hs => stepSwap_ask_le hc t p s hs.le
  generalize hp' : stepSwap ask t p = p' at hat hlt
  unfold stepSwap
  rw [hat]
  cases hask : ask t p.2 with
  | none =>
    rw [← hp']
    simp [stepSwap, hask]
  | some q =>
    have hiff : (∀ s : Fin T, s.val < t.val → ask s p'.2 ≠ some q) ↔
        (∀ s : Fin T, s.val < t.val → ask s p.2 ≠ some q) := by
      constructor <;> intro h s hs
      · rw [← hlt s hs]; exact h s hs
      · rw [hlt s hs]; exact h s hs
    by_cases hf : ∀ s : Fin T, s.val < t.val → ask s p.2 ≠ some q
    · have hf' : ∀ s : Fin T, s.val < t.val → ask s p'.2 ≠ some q := hiff.mpr hf
      dsimp only
      rw [if_pos hf']
      have hp_eq : p' = (Function.update p.1 q (p.2 t), Function.update p.2 t (p.1 q)) := by
        rw [← hp']
        unfold stepSwap
        rw [hask]
        dsimp only
        rw [if_pos hf]
      rw [hp_eq]
      dsimp only
      ext x
      · simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
      · simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    · have hf' : ¬ ∀ s : Fin T, s.val < t.val → ask s p'.2 ≠ some q := fun h => hf (hiff.mp h)
      dsimp only
      rw [if_neg hf', ← hp']
      unfold stepSwap
      rw [hask]
      dsimp only
      rw [if_neg hf]

/-- `stepSwap` as a permutation of `(Q → Ans) × (Fin T → Ans)`. -/
def stepEquiv {T : ℕ} {Q : Type} [DecidableEq Q]
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask) (t : Fin T) :
    Equiv.Perm ((Q → Ans) × (Fin T → Ans)) where
  toFun := stepSwap ask t
  invFun := stepSwap ask t
  left_inv := stepSwap_involutive hc t
  right_inv := stepSwap_involutive hc t

/-- Prefix composition of `stepEquiv` across the first `k ≤ T` slots. -/
def coupleAux {T : ℕ} {Q : Type} [DecidableEq Q]
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask) :
    ∀ (k : ℕ), k ≤ T → Equiv.Perm ((Q → Ans) × (Fin T → Ans))
  | 0, _ => Equiv.refl _
  | k + 1, hk => (coupleAux hc k (Nat.le_of_succ_le hk)).trans (stepEquiv hc ⟨k, hk⟩)

private theorem coupleAux_spec {T : ℕ} {Q : Type} [DecidableEq Q]
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask)
    (k : ℕ) (hk : k ≤ T) (p : (Q → Ans) × (Fin T → Ans)) :
    let pk := coupleAux hc k hk p
    (∀ (s : Fin T) (q : Q), s.val < k → FreshAt ask s pk.2 q → pk.2 s = p.1 q) ∧
    (∀ (q : Q), (∀ s : Fin T, s.val < k → ask s pk.2 ≠ some q) → pk.1 q = p.1 q) := by
  induction k with
  | zero =>
    refine ⟨fun s _ hs => False.elim (Nat.not_lt_zero _ hs), fun _ _ => rfl⟩
  | succ k ih =>
    have hk0 : k ≤ T := Nat.le_of_succ_le hk
    obtain ⟨ih1, ih2⟩ := ih hk0
    set pk := coupleAux hc k hk0 p
    let t : Fin T := ⟨k, hk⟩
    change (∀ (s : Fin T) (q : Q), s.val < k + 1 →
        FreshAt ask s (stepSwap ask t pk).2 q → (stepSwap ask t pk).2 s = p.1 q) ∧
      (∀ (q : Q), (∀ s : Fin T, s.val < k + 1 → ask s (stepSwap ask t pk).2 ≠ some q) →
        (stepSwap ask t pk).1 q = p.1 q)
    have hask_le : ∀ r : Fin T, r.val ≤ k → ask r (stepSwap ask t pk).2 = ask r pk.2 :=
      fun r hr => stepSwap_ask_le hc t pk r hr
    have hfresh_le : ∀ (r : Fin T) (q : Q), r.val ≤ k →
        (FreshAt ask r (stepSwap ask t pk).2 q ↔ FreshAt ask r pk.2 q) := by
      intro r q hr
      unfold FreshAt
      rw [hask_le r hr]
      refine and_congr_right' ⟨fun h u hu => ?_, fun h u hu => ?_⟩
      · rw [← hask_le u (lt_of_lt_of_le hu hr).le]; exact h u hu
      · rw [hask_le u (lt_of_lt_of_le hu hr).le]; exact h u hu
    refine ⟨?_, ?_⟩
    · intro s q hs hfr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · rw [stepSwap_lt ask t pk s hlt]
        exact ih1 s q hlt ((hfresh_le s q hlt.le).mp hfr)
      · have hst : s = t := Fin.ext heq
        subst hst
        obtain ⟨hat, hprev⟩ := (hfresh_le t q le_rfl).mp hfr
        have hpk1 : pk.1 q = p.1 q := ih2 q hprev
        unfold stepSwap
        rw [hat]
        dsimp only
        rw [if_pos hprev]
        dsimp only
        rw [Function.update_self, hpk1]
    · intro q hall
      have hprev : ∀ s : Fin T, s.val < k → ask s pk.2 ≠ some q := by
        intro s hs
        rw [← hask_le s hs.le]
        exact hall s (Nat.lt_succ_of_lt hs)
      have hpk1 : pk.1 q = p.1 q := ih2 q hprev
      have hat_ne : ask t pk.2 ≠ some q := by
        rw [← hask_le t le_rfl]
        exact hall t (Nat.lt_succ_self k)
      unfold stepSwap
      cases hask : ask t pk.2 with
      | none => exact hpk1
      | some q' =>
        have hne : q ≠ q' := by
          intro he
          subst he
          exact hat_ne hask
        dsimp only
        split_ifs with hf
        · dsimp only
          rw [Function.update_of_ne hne, hpk1]
        · exact hpk1

/-- Full `T`-slot coupling permutation on `(Q → Ans) × (Fin T → Ans)`. -/
def coupleEquiv {T : ℕ} {Q : Type} [DecidableEq Q]
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask) :
    Equiv.Perm ((Q → Ans) × (Fin T → Ans)) :=
  coupleAux hc T le_rfl

/-- Every fresh query along the coupled slot vector `ω = (coupleEquiv hc (z, pad)).2` reads `z q`. -/
theorem coupleEquiv_fresh {T : ℕ} {Q : Type} [DecidableEq Q]
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask)
    (z : Q → Ans) (pad : Fin T → Ans) (t : Fin T) (q : Q)
    (hfr : FreshAt ask t (coupleEquiv hc (z, pad)).2 q) :
    (coupleEquiv hc (z, pad)).2 t = z q :=
  (coupleAux_spec hc T le_rfl (z, pad)).1 t q t.isLt hfr

/-- Fundamental adaptive coupling inequality (`LocalRows §3.1`): any event `BadPhys` on `Q → Ans`
that transfers to `BadSlot` on `Fin T → Ans` whenever fresh queries agree has
`pr BadPhys ≤ pr BadSlot`. -/
theorem pr_coupled_le {T : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask)
    {BadPhys : (Q → Ans) → Prop} {BadSlot : (Fin T → Ans) → Prop}
    (htransfer : ∀ (z : Q → Ans) (ω : Fin T → Ans),
      (∀ t q, FreshAt ask t ω q → ω t = z q) → BadPhys z → BadSlot ω) :
    pr BadPhys ≤ pr BadSlot := by
  rw [← pr_fst (Ω' := Fin T → Ans) BadPhys]
  refine (pr_mono (Q := fun p => BadSlot (coupleEquiv hc p).2) ?_).trans
    (((pr_equiv (coupleEquiv hc) (fun p => BadSlot p.2)).trans (pr_snd BadSlot)).le)
  intro p hbad
  exact htransfer p.1 (coupleEquiv hc p).2 (coupleEquiv_fresh hc p.1 p.2) hbad

/-! ### 2. Low-bit extraction on `Fin T → Ans` and slot event bounds -/

/-- Low `b` bits of a 256-bit answer (`Ans = BitVec 256`). -/
def lowBits (b : ℕ) (x : Ans) : Fin (2 ^ b) :=
  ⟨x.toNat % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩

theorem lowBits_val (b : ℕ) (x : Ans) : (lowBits b x).val = x.toNat % 2 ^ b := rfl

/-- Exact bit-splitting equivalence `Ans ≃ Fin (2 ^ b) × Fin (2 ^ (256 - b))` for `b ≤ 256`,
keeping `2 ^ b` symbolic so the kernel never unfolds large powers. -/
def ansSplit (b : ℕ) (hb : b ≤ 256) : Ans ≃ Fin (2 ^ b) × Fin (2 ^ (256 - b)) where
  toFun x := (lowBits b x, ⟨x.toNat / 2 ^ b, by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b), ← pow_add, Nat.sub_add_cancel hb]
    exact x.isLt⟩)
  invFun p := BitVec.ofFin ⟨p.1.val + 2 ^ b * p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have hpow : 2 ^ b * 2 ^ (256 - b) = 2 ^ 256 := by
      rw [← pow_add, add_comm, Nat.sub_add_cancel hb]
    nlinarith⟩
  left_inv x := by
    apply BitVec.eq_of_toNat_eq
    change x.toNat % 2 ^ b + 2 ^ b * (x.toNat / 2 ^ b) = x.toNat
    exact Nat.mod_add_div x.toNat (2 ^ b)
  right_inv p := by
    rcases p with ⟨lo, hi⟩
    have hlo := lo.isLt
    apply Prod.ext <;> apply Fin.ext
    · change (lo.val + 2 ^ b * hi.val) % 2 ^ b = lo.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    · change (lo.val + 2 ^ b * hi.val) / 2 ^ b = hi.val
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hlo, zero_add]

/-- Coordinatewise low/high bit decomposition on `Fin T → Ans`. -/
def slotSplit (T b : ℕ) (hb : b ≤ 256) :
    (Fin T → Ans) ≃ (Fin T → Fin (2 ^ b)) × (Fin T → Fin (2 ^ (256 - b))) :=
  ((Equiv.refl (Fin T)).arrowCongr (ansSplit b hb)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

theorem slotSplit_fst (T b : ℕ) (hb : b ≤ 256) (ω : Fin T → Ans) :
    (slotSplit T b hb ω).1 = fun t => lowBits b (ω t) := rfl

/-- Any event on `Fin T → Ans` implied by a test on `lowBits b` (`b ≤ 256`) satisfies `Projected`. -/
theorem slot_projected {T b : ℕ} (hb : b ≤ 256)
    {bad : (Fin T → Ans) → Prop} {test : (Fin T → Fin (2 ^ b)) → Prop}
    (hcov : ∀ ω : Fin T → Ans, bad ω → test (fun t => lowBits b (ω t))) :
    Projected bad test :=
  ⟨Fin T → Fin (2 ^ (256 - b)), inferInstance,
    ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩⟩, slotSplit T b hb, fun ω h => hcov ω h⟩

/-- Parametric repeat certificate allowing up to `2 ^ k` distinct pairs (`k ≤ 119`),
giving `pr bad ≤ 1 / 2 ^ (119 - k)`. -/
def RepeatsCap {Ω : Type} [Fintype Ω] (k : ℕ) (bad : Ω → Prop) : Prop :=
  ∃ (a : ℕ) (pairs : Finset (Fin a × Fin a)), #pairs ≤ 2 ^ k ∧
    (∀ p ∈ pairs, p.1 ≠ p.2) ∧
    Projected bad (fun t : Fin a → Fin (2 ^ 119) => ∃ p ∈ pairs, t p.2 = t p.1)

theorem RepeatsCap.bound {Ω : Type} [Fintype Ω] {k : ℕ} (hk : k ≤ 119)
    {bad : Ω → Prop} (h : RepeatsCap k bad) : pr bad ≤ 1 / 2 ^ (119 - k) := by
  obtain ⟨a, pairs, small, sep, cover⟩ := h
  have e : (#pairs : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast small
  refine cover.le.trans ((pr_exists pairs _ (1 / ((2 ^ 119 : ℕ) : ℝ))
    (fun p hp => LowClash.pairLow _ (Nat.two_pow_pos 119) _ _ (sep p hp))).trans ?_)
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans (le_of_eq ?_)
  have hpow : ((2 ^ 119 : ℕ) : ℝ) = (2 : ℝ) ^ k * (2 : ℝ) ^ (119 - k) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_cancel' hk]
  rw [hpow]
  field_simp

theorem Repeats.toCap {Ω : Type} [Fintype Ω] {bad : Ω → Prop} (h : Repeats bad) :
    RepeatsCap 30 bad := h

theorem slot_repeatsCap {T k : ℕ} (pairs : Finset (Fin T × Fin T))
    (hcard : #pairs ≤ 2 ^ k) (hsep : ∀ p ∈ pairs, p.1 ≠ p.2)
    {bad : (Fin T → Ans) → Prop}
    (hcov : ∀ ω : Fin T → Ans, bad ω → ∃ p ∈ pairs, lowBits 119 (ω p.2) = lowBits 119 (ω p.1)) :
    RepeatsCap k bad :=
  ⟨T, pairs, hcard, hsep, slot_projected (by decide : 119 ≤ 256) hcov⟩

theorem slot_repeats {T : ℕ} (pairs : Finset (Fin T × Fin T))
    (hcard : #pairs ≤ 2 ^ 30) (hsep : ∀ p ∈ pairs, p.1 ≠ p.2)
    {bad : (Fin T → Ans) → Prop}
    (hcov : ∀ ω : Fin T → Ans, bad ω → ∃ p ∈ pairs, lowBits 119 (ω p.2) = lowBits 119 (ω p.1)) :
    Repeats bad :=
  slot_repeatsCap pairs hcard hsep hcov

theorem slot_join {T b m n : ℕ} (hb : b ≤ 256) (l r : Finset (Fin T))
    (hsep : Disjoint l r) (hl : m ≤ #l) (hr : m ≤ #r)
    {bad : (Fin T → Ans) → Prop}
    (hcov : ∀ ω : Fin T → Ans, bad ω → cntS (lowBits b) l r ω < n) :
    Join bad b m n :=
  ⟨T, l, r, hsep, hl, hr, slot_projected hb fun ω h => by
    simpa only [cntS, id_eq] using hcov ω h⟩

theorem slot_upper {T : ℕ} (k : Fin 3) (sites : Finset Site)
    (x : (j : sites) → Fixed k j.val.1 T)
    {bad : (Fin T → Ans) → Prop}
    (hcov : ∀ ω : Fin T → Ans, bad ω → ∃ j, (x j).short (fun t => lowBits 120 (ω t))) :
    Upper k bad :=
  ⟨T, sites, x, slot_projected (by decide : 120 ≤ 256) hcov⟩

theorem slot_miss124 {T : ℕ} (I J : Finset (Fin T))
    {bad : (Fin T → Ans) → Prop}
    (hcov : ∀ ω : Fin T → Ans, bad ω → miss124 (N := 2 ^ 120) I J (fun t => lowBits 120 (ω t))) :
    Projected bad (miss124 (N := 2 ^ 120) I J) :=
  slot_projected (by decide : 120 ≤ 256) hcov

/-- Static root-child bucket-overflow predicate on `Fin T → Ans` for row `i : Fin 4`. -/
def slotBucketOvf (i : Fin 4) {T : ℕ}
    (slot : Fin 2 → (Fin (rowChildCap i.val) ↪ Fin T)) (ω : Fin T → Ans) : Prop :=
  ∃ side : Fin 2, ∃ b : Fin (rowMod i.val),
    257 ≤ #{t : Fin (rowChildCap i.val) | label120 (rowMod i.val) (ω (slot side t)) = b.val}

theorem slot_bucket_le {T : ℕ} (i : Fin 4)
    (slot : Fin 2 → (Fin (rowChildCap i.val) ↪ Fin T)) :
    pr (slotBucketOvf i slot) ≤ (deltaCap i.val : ℝ) :=
  row_bucket_overflow_le i.isLt slot

/-! ### 3. Enlarged-allowance `Lcap` bounds and coupled `CapEvents` / `CapLocal` / `CapReached` -/

theorem owner_Lcap_bound {Ω : Type} [Fintype Ω] {u : ℕ}
    {root : Ω → Root} {E R : Ω → Prop}
    (w : u = 16 ∨ u = 32 ∨ u = 64)
    (old : Owner 722181 (profile u) E) (rep : RepeatsCap 40 R)
    (cover : ∀ z, ¬ (root z).Good 0 → E z ∨ R z) :
    pr (fun z => ¬ (root z).Good 0) ≤ (Lcap 0 : ℝ) := by
  have price : bill u ≤ 39 / 2 ^ 36 := by
    rcases w with rfl | rfl | rfl
    · exact bill16
    · exact bill32.trans (by norm_num)
    · exact bill64.trans (by norm_num)
  have low : loss 722181 (profile u) ≤ bill u := by
    unfold bill
    exact le_add_of_nonneg_right (by positivity)
  refine (pr_mono cover).trans ((pr_or _ _).trans
    ((add_le_add (old.bound.trans (low.trans price)) (rep.bound (by decide))).trans ?_))
  norm_num [Lcap]

theorem ht0_Lcap_bound {Ω : Type} [Fintype Ω]
    {root : Ω → Root} {E R : Ω → Prop}
    (old : Upper 0 E) (rep : RepeatsCap 34 R)
    (cover : ∀ z, ¬ (root z).Good 1 → E z ∨ R z) :
    pr (fun z => ¬ (root z).Good 1) ≤ (Lcap 1 : ℝ) := by
  refine (pr_mono cover).trans ((pr_or _ _).trans
    ((add_le_add old.bound (rep.bound (by decide))).trans ?_))
  norm_num [exponent, Lcap]

theorem upper_unchanged_Lcap_bound {Ω : Type} [Fintype Ω]
    (k : Fin 2) {root : Ω → Root} {E R : Ω → Prop}
    (old : Upper ⟨k.val + 1, by omega⟩ E) (rep : RepeatsCap 33 R)
    (cover : ∀ z, ¬ (root z).Good ⟨k.val + 2, by omega⟩ → E z ∨ R z) :
    pr (fun z => ¬ (root z).Good ⟨k.val + 2, by omega⟩) ≤ (Lcap (k.val + 2) : ℝ) := by
  refine (pr_mono cover).trans ((pr_or _ _).trans
    ((add_le_add old.bound (rep.bound (by decide))).trans ?_))
  fin_cases k <;> norm_num [exponent, Lcap]

/-- Coupled `CapEvents 0 root ovf` for Owner (`u ∈ {16, 32, 64}`) on any nondraw space `Q → Ans`. -/
theorem owner_coupled_capEvents {T : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask)
    {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    {root : (Q → Ans) → Root} {ovf : (Q → Ans) → Prop}
    {E_slot R_slot X_slot : (Fin T → Ans) → Prop}
    (hold : Owner 722181 (profile u) E_slot)
    (hrep : RepeatsCap 40 R_slot)
    (hextra : Owner 1150000 (extraOwner u) X_slot)
    (slot : Fin 2 → (Fin (rowChildCap 0) ↪ Fin T))
    (cov_old : ∀ z ω, (∀ t q, FreshAt ask t ω q → ω t = z q) →
      ¬ (root z).Good 0 → E_slot ω ∨ R_slot ω)
    (cov_ovf : ∀ z ω, (∀ t q, FreshAt ask t ω q → ω t = z q) →
      (root z).Good 0 ∧ ovf z → slotBucketOvf 0 slot ω)
    (cov_extra : ∀ z ω, (∀ t q, FreshAt ask t ω q → ω t = z q) →
      (root z).Good 0 ∧ ¬ ovf z ∧ ((root z).order 0).length < Ncap 0 → X_slot ω) :
    CapEvents 0 root ovf where
  old := by
    refine (pr_coupled_le hc cov_old).trans ((pr_or E_slot R_slot).trans ?_)
    have price : bill u ≤ 39 / 2 ^ 36 := by
      rcases hu with rfl | rfl | rfl
      · exact bill16
      · exact bill32.trans (by norm_num)
      · exact bill64.trans (by norm_num)
    have low : loss 722181 (profile u) ≤ bill u := by
      unfold bill
      exact le_add_of_nonneg_right (by positivity)
    refine (add_le_add (hold.bound.trans (low.trans price)) (hrep.bound (by decide))).trans ?_
    norm_num [Lcap]
  bucket := (pr_coupled_le hc cov_ovf).trans (slot_bucket_le 0 slot)
  extra := by
    refine (pr_coupled_le hc cov_extra).trans ((owner_extra hextra).trans ?_)
    norm_num [enlargedShortCap]

/-- Coupled `CapEvents 1 root ovf` for HT0 on any nondraw space `Q → Ans`. -/
theorem ht0_coupled_capEvents {T : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask)
    {root : (Q → Ans) → Root} {ovf : (Q → Ans) → Prop}
    {E_slot R_slot here_slot L_slot R'_slot : (Fin T → Ans) → Prop}
    (hold : Upper 0 E_slot)
    (hrep : RepeatsCap 34 R_slot)
    {I J : Finset (Fin T)} (hsep : Disjoint I J) (hI : #I = 11800) (hJ : #J = 11800)
    (htop : Projected here_slot (miss124 (N := 2 ^ 120) I J))
    (hleft : Owner 11800 extraHT L_slot)
    (hright : Owner 11800 extraHT R'_slot)
    (slot : Fin 2 → (Fin (rowChildCap 1) ↪ Fin T))
    (cov_old : ∀ z ω, (∀ t q, FreshAt ask t ω q → ω t = z q) →
      ¬ (root z).Good 1 → E_slot ω ∨ R_slot ω)
    (cov_ovf : ∀ z ω, (∀ t q, FreshAt ask t ω q → ω t = z q) →
      (root z).Good 1 ∧ ovf z → slotBucketOvf 1 slot ω)
    (cov_extra : ∀ z ω, (∀ t q, FreshAt ask t ω q → ω t = z q) →
      (root z).Good 1 ∧ ¬ ovf z ∧ ((root z).order 1).length < Ncap 1 →
      here_slot ω ∨ L_slot ω ∨ R'_slot ω) :
    CapEvents 1 root ovf where
  old := by
    refine (pr_coupled_le hc cov_old).trans ((pr_or E_slot R_slot).trans ?_)
    refine (add_le_add hold.bound (hrep.bound (by decide))).trans ?_
    norm_num [exponent, Lcap]
  bucket := (pr_coupled_le hc cov_ovf).trans (slot_bucket_le 1 slot)
  extra := by
    refine (pr_coupled_le hc cov_extra).trans ?_
    have hex := ht0_extra (g := fun ω => here_slot ω ∨ L_slot ω ∨ R'_slot ω)
      I J (fun _ h => h) hsep hI hJ htop hleft hright
    refine hex.trans ?_
    norm_num [enlargedShortCap]

/-- Coupled `CapEvents` for unchanged upper rows HT1 (`k = 0`, `i = 2`) and HT2 (`k = 1`, `i = 3`).
Because `Ncap i.val = Oold i.val`, `(root z).Good i` automatically rules out `((root z).order i).length < Ncap i.val`. -/
theorem upper_unchanged_coupled_capEvents {T : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (k : Fin 2)
    {ask : Fin T → (Fin T → Ans) → Option Q} (hc : Causal ask)
    {root : (Q → Ans) → Root} {ovf : (Q → Ans) → Prop}
    {E_slot R_slot : (Fin T → Ans) → Prop}
    (hold : Upper ⟨k.val + 1, by omega⟩ E_slot)
    (hrep : RepeatsCap 33 R_slot)
    (slot : Fin 2 → (Fin (rowChildCap (k.val + 2)) ↪ Fin T))
    (cov_old : ∀ z ω, (∀ t q, FreshAt ask t ω q → ω t = z q) →
      ¬ (root z).Good ⟨k.val + 2, by omega⟩ → E_slot ω ∨ R_slot ω)
    (cov_ovf : ∀ z ω, (∀ t q, FreshAt ask t ω q → ω t = z q) →
      (root z).Good ⟨k.val + 2, by omega⟩ ∧ ovf z →
      slotBucketOvf ⟨k.val + 2, by omega⟩ slot ω) :
    CapEvents ⟨k.val + 2, by omega⟩ root ovf where
  old := by
    refine (pr_coupled_le hc cov_old).trans ((pr_or E_slot R_slot).trans ?_)
    refine (add_le_add hold.bound (hrep.bound (by decide))).trans ?_
    fin_cases k <;> norm_num [exponent, Lcap]
  bucket := (pr_coupled_le hc cov_ovf).trans (slot_bucket_le ⟨k.val + 2, by omega⟩ slot)
  extra := by
    let i : Fin 4 := ⟨k.val + 2, by omega⟩
    have heq : Ncap i.val = Oold i.val := by
      fin_cases k <;> rfl
    have hempty : ∀ z : Q → Ans,
        ¬ ((root z).Good i ∧ ¬ ovf z ∧ ((root z).order i).length < Ncap i.val) := by
      rintro z ⟨hg, _, hlt⟩
      rw [heq] at hlt
      exact not_lt_of_ge ((root z).minimum i hg) hlt
    have hzero : pr (fun z : Q → Ans =>
        (root z).Good i ∧ ¬ ovf z ∧ ((root z).order i).length < Ncap i.val) = 0 := by
      simp [pr, hempty]
    rw [hzero]
    exact (cap_nonneg i).2.2

/-- Assemble `CapLocal` directly from `CapEvents i root ovf` and the local execution simulation. -/
theorem capLocal_of_events {D : Finset Query} {i : Fin 4} {p : Digest.Place} {b c : ℕ}
    {s : MachineState} {O Out : Type}
    (h : Header D i p b c) (n : ℕ) (u : D → Ans) (tape : Fin (2 ^ 25) → Ans)
    (F : Stages O Out) (t : Hash)
    (carry : ((drawSplit h.draw).N → Ans) → Fin (newCT i.val))
    (root : ((drawSplit h.draw).N → Ans) → Root)
    (ovf : ((drawSplit h.draw).N → Ans) → Prop)
    (events : CapEvents i root ovf)
    (sim : ∀ v : R D i.val p → Ans,
      let z := ((drawSplit h.draw).equiv v).1
      (root z).Good i → ¬ ovf z → localFailure i p F (oracleAt s n u tape v) t →
      lost (strictHit (carry z)) (matchOffer (carry z))
        (fun j => oracleAt s n u tape v (packet i.val b c (payload j)))
        ((root z).order i) 14 = true) :
    CapLocal h s n u tape F t :=
  ⟨carry, root, ovf, events, sim⟩

/-- Assemble `CapReached` directly from `CapEvents` and the reached-stage execution simulation. -/
theorem capReached_of_events {D : Finset Query} {i : Fin 4} {p : Digest.Place} {b c : ℕ}
    {s : MachineState} {O Out : Type} {S : Salt → BitVec 256 → Stages O Out}
    (h : Header D i p b c) (n : ℕ) (x : RetryPrefix.Env D (2 ^ 25))
    (a : BitVec 256) (u : D → Ans)
    (supply :
      let tape := Function.update x.2 (Refresh.pos (2 ^ 25) n) a
      let F := fixedStages s S n u a
      let t := oracleAt (i := i) (p := p) s n u tape (fun _ => 0)
      Reached i p F t →
      ∃ (carry : ((drawSplit h.draw).N → Ans) → Fin (newCT i.val))
        (root : ((drawSplit h.draw).N → Ans) → Root)
        (ovf : ((drawSplit h.draw).N → Ans) → Prop),
        CapEvents i root ovf ∧
        ∀ v : R D i.val p → Ans,
          let z := ((drawSplit h.draw).equiv v).1
          (root z).Good i → ¬ ovf z → localFailure i p F (oracleAt s n u tape v) t →
          lost (strictHit (carry z)) (matchOffer (carry z))
            (fun j => oracleAt s n u tape v (packet i.val b c (payload j)))
            ((root z).order i) 14 = true) :
    CapReached h s S n x a u :=
  supply

#print axioms stepSwap_involutive
#print axioms coupleEquiv_fresh
#print axioms pr_coupled_le
#print axioms slot_projected
#print axioms RepeatsCap.bound
#print axioms slot_repeatsCap
#print axioms slot_repeats
#print axioms slot_join
#print axioms slot_upper
#print axioms slot_miss124
#print axioms slot_bucket_le
#print axioms owner_Lcap_bound
#print axioms ht0_Lcap_bound
#print axioms upper_unchanged_Lcap_bound
#print axioms owner_coupled_capEvents
#print axioms ht0_coupled_capEvents
#print axioms upper_unchanged_coupled_capEvents
#print axioms capLocal_of_events
#print axioms capReached_of_events

end
end Uniform2752.GiveUp.LogRows.Orders
