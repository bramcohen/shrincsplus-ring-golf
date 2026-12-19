import Uniform2754HighSourceOrderedEventSpecialDef
import Uniform2754HighSourceOrderedEventSpecialCover
import Uniform2754HighSourceOrderedEventCore
/-!
The gated core sum `GCs` and its pointwise supersolution (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `coparent_of_shared` : two different sites with a common kid are partners: `y = sh x` or `x = sh y`
  (the co-parents of `x` are exactly `sh x` and the `y` with `sh y = x`).
* `kids_single_disjoint` : the kid sets of two sites that are not partners are disjoint.
* `GCs` : Dan's `GC` with the gate `ordPairs = 0` and `(1+b)^rootPairs` in place of `(1+b)^pairsOf`
  (every bond of the history is a bond to a root).
* `GCs_le` : for site weights `S >= 0` with
  `(1+a) <= S` on roots, `(1+b) * prod_(kids) (1 + pp S) <= S` on non-root partners of the root,
  `prod_(kids) (1 + pp S) - 1 <= S` on the other non-roots, and root factors `Gamma`,
  `GCs n t T <= prod_(s < n) Gamma (t+s) * prod_(x in T) S t x`.
  The justified-core sum is an exact product (`sum_cover`) because a non-event node shares no kid
  with any other node of `T union roots`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem coparent_of_shared {x y : Site} {b b' : Bool} (h : step x b = step y b') (hne : x ≠ y) :
    y = sh x ∨ x = sh y := by
  cases b <;> cases b'
  · exact absurd (step_inj false h) hne
  · exact Or.inl (step_partner h)
  · exact Or.inr (step_partner h.symm)
  · exact absurd (step_inj true h) hne

theorem kids_single_disjoint {x y : Site} (hne : x ≠ y) (h1 : sh x ≠ y) (h2 : sh y ≠ x) :
    Disjoint (kids {x}) (kids {y}) := by
  rw [Finset.disjoint_left]
  intro c hc hc'
  obtain ⟨x', hx', b, hb⟩ := (mem_kids _ _).mp hc
  obtain ⟨y', hy', b', hb'⟩ := (mem_kids _ _).mp hc'
  rw [Finset.mem_singleton] at hx' hy'
  subst hx'
  subst hy'
  rcases coparent_of_shared (hb.trans hb'.symm) hne with h | h
  · exact h1 h.symm
  · exact h2 h.symm

theorem kids_union (A B : Finset Site) : kids (A ∪ B) = kids A ∪ kids B := by
  ext c
  simp only [mem_kids, Finset.mem_union]
  constructor
  · rintro ⟨x, hx | hx, b, hb⟩
    · exact Or.inl ⟨x, hx, b, hb⟩
    · exact Or.inr ⟨x, hx, b, hb⟩
  · rintro (⟨x, hx, b, hb⟩ | ⟨x, hx, b, hb⟩)
    · exact ⟨x, Or.inl hx, b, hb⟩
    · exact ⟨x, Or.inr hx, b, hb⟩

/-- The gated core sum. -/
def GCs (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    ℕ → ℕ → Finset Site → ℚ
  | 0, t, T => if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0
  | n + 1, t, T =>
      if ordPairs (roots t) T = 0 then
        (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ rootPairs (roots t) T *
            ∑ T' ∈ (kids (T ∪ roots t)).powerset,
              if coreOK (roots t) T T' then
                pp q r F t ^ T'.card * GCs q r F roots a b n (t + 1) T'
              else 0)
      else 0

/-- Under the gate every event node outside the roots is a partner of a root. -/
theorem event_root_partner {R T : Finset Site} (hg : ordPairs R T = 0) {x : Site} (hxT : x ∈ T)
    (hxR : x ∉ R) (hev : inEv R T x) : sh x ∈ R ∨ ∃ y ∈ R, sh y = x := by
  have hE : ((T ∪ R).filter fun z => sh z ∈ T ∪ R ∧ (z ∉ R ∧ sh z ∉ R)) = ∅ :=
    Finset.card_eq_zero.mp hg
  have hno : ∀ z ∈ T ∪ R, sh z ∈ T ∪ R → z ∈ R ∨ sh z ∈ R := by
    intro z hz hsz
    by_contra hcon
    push_neg at hcon
    have hmem : z ∈ (T ∪ R).filter fun z => sh z ∈ T ∪ R ∧ (z ∉ R ∧ sh z ∉ R) :=
      Finset.mem_filter.mpr ⟨hz, hsz, hcon.1, hcon.2⟩
    rw [hE] at hmem
    exact Finset.notMem_empty z hmem
  rcases hev with h | h | ⟨y, hy, hyx⟩
  · exact absurd h hxR
  · rcases hno x (Finset.mem_union_left _ hxT) h with h' | h'
    · exact absurd h' hxR
    · exact Or.inl h'
  · have hsx : sh y ∈ T ∪ R := by rw [hyx]; exact Finset.mem_union_left _ hxT
    rcases hno y hy hsx with h' | h'
    · exact Or.inr ⟨y, h', hyx⟩
    · rw [hyx] at h'
      exact absurd h' hxR

section GS
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) {a b : ℕ → ℚ}
  (S : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
include hr

theorem GCs_le (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ S t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ S t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c)) - 1 ≤ S t x) :
    ∀ (n t : ℕ) (T : Finset Site),
      GCs q r F roots a b n t T ≤ Cg Γ n t * ∏ x ∈ T, S t x := by
  have hCg : ∀ n t, 1 ≤ Cg Γ n t := by
    intro n
    induction n with
    | zero => intro t; simp [Cg]
    | succ n ih =>
      intro t
      show 1 ≤ Γ t * Cg Γ n (t + 1)
      exact one_le_mul_of_one_le_of_one_le (hΓ1 t) (ih (t + 1))
  have hSP : ∀ t (Y : Finset Site), 0 ≤ ∏ x ∈ Y, S t x :=
    fun t Y => Finset.prod_nonneg fun x _ => hS0 t x
  intro n
  induction n with
  | zero =>
    intro t T
    show (if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0) ≤ 1 * ∏ x ∈ T, S t x
    rw [one_mul]
    split_ifs with hT
    · have e : T ∩ roots t = T := Finset.inter_eq_left.mpr hT
      rw [e, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by linarith [ha t])
        (fun x hx => hHit t x (hT hx))
    · exact hSP t T
  | succ n ih =>
    intro t T
    show (if ordPairs (roots t) T = 0 then
        (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ rootPairs (roots t) T *
            ∑ T' ∈ (kids (T ∪ roots t)).powerset,
              if coreOK (roots t) T T' then
                pp q r F t ^ T'.card * GCs q r F roots a b n (t + 1) T'
              else 0)
      else 0) ≤ Cg Γ (n + 1) t * ∏ x ∈ T, S t x
    split_ifs with hgate
    · set R := roots t with hR
      set p := pp q r F t with hp
      have hp0 : 0 ≤ p := hr.hpp t
      set Z := T ∪ R with hZ
      set N := T.filter (fun x => ¬ inEv R T x) with hNdef
      have hNT : N ⊆ T := Finset.filter_subset _ _
      have hNmem : ∀ x, x ∈ N ↔ x ∈ T ∧ ¬ inEv R T x := fun x => Finset.mem_filter
      have hNR : ∀ x ∈ N, x ∉ R := fun x hx hxR =>
        ((hNmem x).mp hx).2 (Or.inl hxR)
      have hNZ : N ⊆ Z := fun x hx => Finset.mem_union_left _ (hNT hx)
      -- the kid factor of a site
      have hfac : ∀ c, 1 ≤ 1 + p * S (t + 1) c := fun c => by
        have := mul_nonneg hp0 (hS0 (t + 1) c)
        linarith
      have hk1 : ∀ x, 1 ≤ ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) :=
        fun x => one_le_prod_sd _ _ fun c _ => hfac c
      -- disjointness of the blocks of the non-event nodes
      have hND : ∀ x ∈ N, ∀ y ∈ Z, y ∉ N → Disjoint (kids {x}) (kids {y}) := by
        intro x hx y hy hyN
        have hxn := (hNmem x).mp hx
        refine kids_single_disjoint (fun h => hyN (h ▸ hx)) ?_ ?_
        · intro h
          exact hxn.2 (Or.inr (Or.inl (h ▸ hy)))
        · intro h
          exact hxn.2 (Or.inr (Or.inr ⟨y, hy, h⟩))
      have hNN : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → Disjoint (kids {x}) (kids {y}) := by
        intro x hx y hy hne
        have hxn := (hNmem x).mp hx
        refine kids_single_disjoint hne ?_ ?_
        · intro h
          exact hxn.2 (Or.inr (Or.inl (h ▸ hNZ hy)))
        · intro h
          exact hxn.2 (Or.inr (Or.inr ⟨y, hNZ hy, h⟩))
      -- the kids of Z split
      set K0 := kids (Z \ N) with hK0
      have hKZ : kids Z = K0 ∪ N.biUnion (fun x => kids {x}) := by
        have e1 : Z = (Z \ N) ∪ N := (Finset.sdiff_union_of_subset hNZ).symm
        have e2 : kids Z = kids (Z \ N) ∪ kids N := by
          conv_lhs => rw [e1]
          exact kids_union _ _
        rw [e2, kids_eq_biUnion N]
      have hdis1 : ∀ x ∈ N, Disjoint (kids {x}) K0 := by
        intro x hx
        rw [hK0, kids_eq_biUnion (Z \ N), Finset.disjoint_biUnion_right]
        intro y hy
        exact hND x hx y (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2
      have hcover : ∀ T' : Finset Site, coreOK R T T' ↔ ∀ x ∈ N, ∃ c ∈ T', c ∈ kids {x} := by
        intro T'
        constructor
        · intro hc x hx
          have hxn := (hNmem x).mp hx
          rcases hc x hxn.1 with h | ⟨c, hcT, b', hb'⟩
          · exact absurd h hxn.2
          · exact ⟨c, hcT, (mem_kids _ _).mpr ⟨x, Finset.mem_singleton_self x, b', hb'⟩⟩
        · intro h x hx
          by_cases hev : inEv R T x
          · exact Or.inl hev
          · obtain ⟨c, hcT, hck⟩ := h x ((hNmem x).mpr ⟨hx, hev⟩)
            obtain ⟨x', hx', b', hb'⟩ := (mem_kids _ _).mp hck
            rw [Finset.mem_singleton] at hx'
            subst hx'
            exact Or.inr ⟨c, hcT, b', hb'⟩
      -- step A : the sum over justified kid sets
      have hA : ∑ T' ∈ (kids Z).powerset,
          (if coreOK R T T' then p ^ T'.card * GCs q r F roots a b n (t + 1) T' else 0) ≤
          Cg Γ n (t + 1) *
            ((∏ c ∈ K0, (1 + p * S (t + 1) c)) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)) := by
        have hcv := sum_cover (fun c => p * S (t + 1) c) (fun x => kids {x}) N K0 hdis1 hNN
        beta_reduce at hcv
        rw [← hKZ] at hcv
        rw [← hcv, Finset.mul_sum]
        refine Finset.sum_le_sum fun T' _ => ?_
        by_cases hc : coreOK R T T'
        · rw [if_pos hc, if_pos ((hcover T').mp hc)]
          have e : ∏ c ∈ T', (p * S (t + 1) c) = p ^ T'.card * ∏ c ∈ T', S (t + 1) c := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
          rw [e, ← mul_assoc, mul_comm (Cg Γ n (t + 1)) (p ^ T'.card), mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih (t + 1) T') (pow_nonneg hp0 _)
        · rw [if_neg hc, if_neg (fun h => hc ((hcover T').mpr h))]
          simp
      -- step B : products over the non-event sites
      have hGZ : Z \ N = R ∪ ((T \ R) \ N) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, hZ]
        constructor
        · rintro ⟨hx | hx, hxn⟩
          · by_cases hxR : x ∈ R
            · exact Or.inl hxR
            · exact Or.inr ⟨⟨hx, hxR⟩, hxn⟩
          · exact Or.inl hx
        · rintro (hx | ⟨⟨hx, _⟩, hxn⟩)
          · refine ⟨Or.inr hx, fun hxn => hNR x hxn hx⟩
          · exact ⟨Or.inl hx, hxn⟩
      have hGdisj : Disjoint R ((T \ R) \ N) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx').1).2 hx
      have hB : ∏ c ∈ K0, (1 + p * S (t + 1) c) ≤
          Γ t * ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) := by
        calc ∏ c ∈ K0, (1 + p * S (t + 1) c)
            ≤ ∏ x ∈ Z \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) := by
              rw [hK0, kids_eq_biUnion (Z \ N)]
              exact prod_biUnion_le _ _ _ hfac
          _ = (∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) *
                ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) := by
              rw [hGZ, Finset.prod_union hGdisj]
          _ ≤ Γ t * ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) :=
              mul_le_mul_of_nonneg_right (hGam t)
                (Finset.prod_nonneg fun x _ => by linarith [hk1 x])
      -- step C : rewards
      have hD1 : (1 + a t) ^ (T ∩ R).card ≤ ∏ x ∈ T ∩ R, S t x := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => by linarith [ha t])
          (fun x hx => hHit t x (Finset.mem_inter.mp hx).2)
      have hD2 : (1 + b t) ^ rootPairs R T ≤ ∏ y ∈ T \ R, bumpS (b t) R y :=
        rootPairs_le_bump (b t) (hb t) R T (hroot1 t)
      have hNsub : N ⊆ T \ R := fun x hx => Finset.mem_sdiff.mpr ⟨hNT hx, hNR x hx⟩
      have hbump1 : ∀ x ∈ N, bumpS (b t) R x = 1 := by
        intro x hx
        have hxn := (hNmem x).mp hx
        unfold bumpS
        rw [if_neg]
        intro h
        rcases h with h | ⟨y, hy, hyx⟩
        · exact hxn.2 (Or.inr (Or.inl (Finset.mem_union_right _ h)))
        · exact hxn.2 (Or.inr (Or.inr ⟨y, Finset.mem_union_right _ hy, hyx⟩))
      have hbN : ∏ y ∈ N, bumpS (b t) R y = 1 :=
        Finset.prod_eq_one hbump1
      have hbsplit : ∏ y ∈ T \ R, bumpS (b t) R y =
          (∏ y ∈ (T \ R) \ N, bumpS (b t) R y) := by
        rw [← Finset.prod_sdiff hNsub, hbN, mul_one]
      have hEvR : ∀ x ∈ (T \ R) \ N, bumpS (b t) R x * ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) ≤
          S t x := by
        intro x hx
        have h1 := Finset.mem_sdiff.mp hx
        have h2 := Finset.mem_sdiff.mp h1.1
        have hev : inEv R T x := by
          by_contra hne
          exact h1.2 ((hNmem x).mpr ⟨h2.1, hne⟩)
        have hrp := event_root_partner hgate h2.1 h2.2 hev
        have hbx : bumpS (b t) R x = 1 + b t := by
          unfold bumpS
          rw [if_pos hrp]
        rw [hbx]
        exact hEv t x h2.2 hrp
      have hGenN : ∀ x ∈ N, (∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1 ≤ S t x := by
        intro x hx
        have hxn := (hNmem x).mp hx
        refine hGen t x (hNR x hx) ?_
        intro h
        rcases h with h | ⟨y, hy, hyx⟩
        · exact hxn.2 (Or.inr (Or.inl (Finset.mem_union_right _ h)))
        · exact hxn.2 (Or.inr (Or.inr ⟨y, Finset.mem_union_right _ hy, hyx⟩))
      -- assemble
      have hCn : 0 ≤ Cg Γ n (t + 1) := by linarith [hCg n (t + 1)]
      have hΓ0 : 0 ≤ Γ t := by linarith [hΓ1 t]
      have hsplit : ∏ x ∈ T, S t x = (∏ x ∈ T ∩ R, S t x) * ∏ x ∈ T \ R, S t x :=
        (Finset.prod_inter_mul_prod_diff T R (fun x => S t x)).symm
      have hSsplit : ∏ x ∈ T \ R, S t x =
          (∏ x ∈ (T \ R) \ N, S t x) * ∏ x ∈ N, S t x :=
        (Finset.prod_sdiff hNsub (f := fun x => S t x)).symm
      have hkE : 0 ≤ ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) :=
        Finset.prod_nonneg fun x _ => by linarith [hk1 x]
      have hgN : 0 ≤ ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1) :=
        Finset.prod_nonneg fun x _ => by linarith [hk1 x]
      have hbE : 0 ≤ ∏ y ∈ (T \ R) \ N, bumpS (b t) R y :=
        Finset.prod_nonneg fun y _ => by linarith [one_le_bumpS (hb t) R y]
      have hEprod : (∏ y ∈ (T \ R) \ N, bumpS (b t) R y) *
          (∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) *
          (∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)) ≤
          ∏ x ∈ T \ R, S t x := by
        rw [hSsplit, ← Finset.prod_mul_distrib]
        refine mul_le_mul ?_ ?_ hgN (Finset.prod_nonneg fun x _ => hS0 t x)
        · exact Finset.prod_le_prod (fun x _ => mul_nonneg
            (by linarith [one_le_bumpS (hb t) R x]) (by linarith [hk1 x])) hEvR
        · exact Finset.prod_le_prod (fun x hx => by linarith [hk1 x]) hGenN
      have hC1 : (1 + b t) ^ rootPairs R T *
          ∑ T' ∈ (kids Z).powerset,
            (if coreOK R T T' then p ^ T'.card * GCs q r F roots a b n (t + 1) T' else 0) ≤
          Cg Γ n (t + 1) * Γ t * ∏ x ∈ T \ R, S t x := by
        have hs : ∑ T' ∈ (kids Z).powerset,
            (if coreOK R T T' then p ^ T'.card * GCs q r F roots a b n (t + 1) T' else 0) ≤
            Cg Γ n (t + 1) * (Γ t * ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x},
              (1 + p * S (t + 1) c)) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1))) := by
          refine le_trans hA (mul_le_mul_of_nonneg_left ?_ hCn)
          calc (∏ c ∈ K0, (1 + p * S (t + 1) c)) *
                ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)
              ≤ (Γ t * ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) *
                ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1) :=
                mul_le_mul_of_nonneg_right hB hgN
            _ = Γ t * ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) *
                ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)) := by ring
        have hpow : (1 + b t) ^ rootPairs R T ≤ ∏ y ∈ (T \ R) \ N, bumpS (b t) R y := by
          rw [← hbsplit]; exact hD2
        have hpow0 : 0 ≤ (1 + b t) ^ rootPairs R T := pow_nonneg (by linarith [hb t]) _
        have hRHS0 : 0 ≤ Cg Γ n (t + 1) * (Γ t * ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x},
              (1 + p * S (t + 1) c)) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1))) :=
          mul_nonneg hCn (mul_nonneg hΓ0 (mul_nonneg hkE hgN))
        calc (1 + b t) ^ rootPairs R T *
              ∑ T' ∈ (kids Z).powerset,
                (if coreOK R T T' then p ^ T'.card * GCs q r F roots a b n (t + 1) T' else 0)
            ≤ (1 + b t) ^ rootPairs R T *
              (Cg Γ n (t + 1) * (Γ t * ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x},
                (1 + p * S (t + 1) c)) *
                ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)))) :=
              mul_le_mul_of_nonneg_left hs hpow0
          _ ≤ (∏ y ∈ (T \ R) \ N, bumpS (b t) R y) *
              (Cg Γ n (t + 1) * (Γ t * ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x},
                (1 + p * S (t + 1) c)) *
                ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)))) :=
              mul_le_mul_of_nonneg_right hpow hRHS0
          _ = Cg Γ n (t + 1) * Γ t * ((∏ y ∈ (T \ R) \ N, bumpS (b t) R y) *
                (∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) *
                ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)) := by ring
          _ ≤ Cg Γ n (t + 1) * Γ t * ∏ x ∈ T \ R, S t x :=
              mul_le_mul_of_nonneg_left hEprod (mul_nonneg hCn hΓ0)
      calc (1 + a t) ^ (T ∩ R).card *
            ((1 + b t) ^ rootPairs R T *
              ∑ T' ∈ (kids Z).powerset,
                (if coreOK R T T' then p ^ T'.card * GCs q r F roots a b n (t + 1) T' else 0))
          ≤ (1 + a t) ^ (T ∩ R).card * (Cg Γ n (t + 1) * Γ t * ∏ x ∈ T \ R, S t x) :=
            mul_le_mul_of_nonneg_left hC1 (pow_nonneg (by linarith [ha t]) _)
        _ ≤ (∏ x ∈ T ∩ R, S t x) * (Cg Γ n (t + 1) * Γ t * ∏ x ∈ T \ R, S t x) :=
            mul_le_mul_of_nonneg_right hD1
              (mul_nonneg (mul_nonneg hCn hΓ0) (Finset.prod_nonneg fun x _ => hS0 t x))
        _ = Cg Γ (n + 1) t * ∏ x ∈ T, S t x := by
            rw [hsplit]
            show _ = Γ t * Cg Γ n (t + 1) * _
            ring
    · exact mul_nonneg (by linarith [hCg (n + 1) t]) (hSP t T)

end GS

#print axioms coparent_of_shared
#print axioms kids_single_disjoint
#print axioms event_root_partner
#print axioms GCs_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
