import Uniform2754HighSourceEventLemmas
/-!
Cone pins for the ordered-cell bound `blockDominance` (rabatelr-1, CH45).
Geometry from `Uniform2754HighSourceOrderedDeparted.md` (bramcohen-w1-CH24) §0, §1, §3(a) and "Pinned helpers".
No probability.

* `ConeDesc r l N` : `N` is reached from `r` in `l` steps.  `ConeNode k x t l N` is a depth-`l` node of the
  target's day-`t` cone (root `Sibling` on date `t+1`, so depth `l` sits on date `t+1+l`).
* `Touches p t s h` : helper `h` is a leaf witness of the `Joined` recursion rooted at `s` on date `t`
  (Visited at a depth-`l` node, or Sent on date `t+l` to a depth-`(l+1)` node).
* `joined_two_witnesses`, `cone_two_helpers` : a `Joined` cone whose root nobody visits has two distinct witnesses,
  so a valid day with no Direct helper is covered by two distinct helpers.
* `visited_pin`, `sent_pin`, `pin_offset` : a pinned helper is inert (no Direct resolution, not on the target's site)
  until date `t+10` (Visited) or `t+9` (Sent), hence for the rest of a 4-day block.

The route is one invariant on an integer lift `E` of the offset `y - x (mod 2049)`:
`1 ≤ |E|` and `|E| + 1 ≤ K`, with `K` doubling per step.  A resolution or a companion forces the offset into
`{0, 1024, 1025}`, which the invariant excludes while `K ≤ 1024`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section

/-! ### Cone nodes and witnesses -/

/-- `N` is reached from the root `r` in `l` steps. -/
inductive ConeDesc (r : Site) : ℕ → Site → Prop
  | root : ConeDesc r 0 r
  | child {l : ℕ} {N : Site} (b : Bool) : ConeDesc r l N → ConeDesc r (l+1) (step N b)

/-- A depth-`l` node of the target's day-`t` cone; it sits on date `t + 1 + l`. -/
abbrev ConeNode (k : Fin 3) (x : Ticket) (t l : ℕ) (N : Site) : Prop :=
  ConeDesc (Sibling (Event.path k x) t) l N

/-- Helper `h` is a leaf witness of the `Joined` recursion rooted at `s` on date `t`. -/
def Touches {H : Type} (p : Tapes H) (t : ℕ) (s : Site) (h : H) : Prop :=
  ∃ l N, (ConeDesc s l N ∧ p.pos h (t+l) = N) ∨
    (ConeDesc s (l+1) N ∧ step (p.pos h (t+l)) (!(p.dir h (t+l))) = N)

theorem coneDesc_shift {s N : Site} {b : Bool} {l : ℕ} (h : ConeDesc (step s b) l N) :
    ConeDesc s (l+1) N := by
  induction h with
  | root => exact ConeDesc.child b ConeDesc.root
  | child c _ ih => exact ConeDesc.child c ih

theorem touches_lift {H : Type} {p : Tapes H} {t : ℕ} {s : Site} {b : Bool} {h : H}
    (hT : Touches p (t+1) (step s b) h) : Touches p t s h := by
  obtain ⟨l, N, ⟨hd, e⟩ | ⟨hd, e⟩⟩ := hT
  · refine ⟨l+1, N, Or.inl ⟨coneDesc_shift hd, ?_⟩⟩
    rw [show t + (l+1) = t + 1 + l by omega]
    exact e
  · refine ⟨l+1, N, Or.inr ⟨coneDesc_shift hd, ?_⟩⟩
    rw [show t + (l+1) = t + 1 + l by omega]
    exact e

theorem joined_some {H : Type} (p : Tapes H) (n : ℕ) :
    ∀ (t : ℕ) (s : Site), Joined p n t s → ∃ h, Touches p t s h := by
  induction n with
  | zero =>
    rintro t s ⟨h, e⟩
    exact ⟨h, 0, s, Or.inl ⟨ConeDesc.root, e⟩⟩
  | succ n ih =>
    intro t s hj
    rcases hj false with hj' | ⟨h, e⟩
    · obtain ⟨h, hT⟩ := ih (t+1) (step s false) hj'
      exact ⟨h, touches_lift hT⟩
    · exact ⟨h, 0, step s false, Or.inr ⟨ConeDesc.child false ConeDesc.root, e⟩⟩

/-- The lone-helper collapse: a `Joined` cone whose only witness is `h0` has `h0` at its root. -/
theorem joined_only {H : Type} (p : Tapes H) (h0 : H) (n : ℕ) :
    ∀ (t : ℕ) (s : Site), (∀ h, Touches p t s h → h = h0) → Joined p n t s → p.pos h0 t = s := by
  induction n with
  | zero =>
    rintro t s hw ⟨h, e⟩
    have := hw h ⟨0, s, Or.inl ⟨ConeDesc.root, e⟩⟩
    subst this
    exact e
  | succ n ih =>
    intro t s hw hj
    have F : ∀ b, p.pos h0 (t+1) = step s b ∨ step (p.pos h0 t) (!(p.dir h0 t)) = step s b := by
      intro b
      rcases hj b with hj' | ⟨h, e⟩
      · exact Or.inl (ih (t+1) (step s b) (fun h hT => hw h (touches_lift hT)) hj')
      · have := hw h ⟨0, step s b, Or.inr ⟨ConeDesc.child b ConeDesc.root, e⟩⟩
        subst this
        exact Or.inr e
    rw [p.follows h0 t] at F
    have pp : ∀ b, step (p.pos h0 t) (p.dir h0 t) = step s b →
        step (p.pos h0 t) (!(p.dir h0 t)) = step s (!b) → p.pos h0 t = s := by
      intro b e1 e2
      have q1 : Pair s (step (p.pos h0 t) (p.dir h0 t)) := by rw [e1]; exact pairStep s b
      have q2 : Pair s (step (p.pos h0 t) (!(p.dir h0 t))) := by rw [e2]; exact pairStep s (!b)
      exact (pairParent q1 q2).symm
    rcases F false with a | a <;> rcases F true with c | c
    · exact absurd (a.symm.trans c) (distinct s)
    · exact pp false a c
    · exact pp true c a
    · exact absurd (a.symm.trans c) (distinct s)

/-- A `Joined` cone whose root nobody visits has two distinct leaf witnesses. -/
theorem joined_two_witnesses {H : Type} (p : Tapes H) {n t : ℕ} {s : Site} (hj : Joined p n t s)
    (hno : ∀ h, p.pos h t ≠ s) :
    ∃ h₁ h₂, h₁ ≠ h₂ ∧ Touches p t s h₁ ∧ Touches p t s h₂ := by
  by_contra hc
  obtain ⟨h0, hT0⟩ := joined_some p n t s hj
  have hw : ∀ h, Touches p t s h → h = h0 := by
    intro h hT
    by_contra hne
    exact hc ⟨h, h0, hne, hT, hT0⟩
  exact hno h0 (joined_only p h0 n t s hw hj)

/-- A valid day with no Direct helper is covered by two distinct helpers of the bucket, each a leaf witness
of the day's `Joined` cone. -/
theorem cone_two_helpers (k : Fin 3) {n : ℕ} (b : Bucket n) (x : Ticket) (t : ℕ)
    (hv : Event.valid k b x t) (hnd : ∀ i, ¬ resolves k x (b i) t) :
    ∃ i j : Fin n, i ≠ j ∧
      Touches (Event.tapes k b) (t+1) (Sibling (Event.path k x) t) i ∧
      Touches (Event.tapes k b) (t+1) (Sibling (Event.path k x) t) j := by
  rcases hv with hj | ⟨h, e, hd⟩
  · refine joined_two_witnesses (Event.tapes k b) hj fun h e => hnd h (Or.inl e)
  · exact absurd (Or.inr ⟨e, hd⟩) (hnd h)

/-! ### The offset invariant -/

/-- `E` is an integer lift of the offset `Y - W (mod 2049)`. -/
def OffBy (Y W : Site) (E : ℤ) : Prop := ((Y.val : ℤ) - W.val - E) % 2049 = 0

/-- The invariant: `1 ≤ |E|` and `|E| + 1 ≤ K`. -/
def OffGood (K E : ℤ) : Prop := (1 ≤ E ∧ E + 1 ≤ K) ∨ (1 ≤ -E ∧ -E + 1 ≤ K)

theorem offBy_step {Y W : Site} {E : ℤ} (b c : Bool) (h : OffBy Y W E) :
    OffBy (step Y b) (step W c) (2*E + b.toNat - c.toNat) := by
  unfold OffBy at *
  rw [step_val, step_val]
  have := Y.isLt
  have := W.isLt
  have := Bool.toNat_le b
  have := Bool.toNat_le c
  omega

theorem offGood_step {K E : ℤ} (b c : Bool) (g : OffGood K E) :
    OffGood (2*K) (2*E + b.toNat - c.toNat) := by
  unfold OffGood at *
  have := Bool.toNat_le b
  have := Bool.toNat_le c
  omega

/-- Single-helper resolution without the digit test. -/
def resolvesP (py px : Path) (u : ℕ) : Prop :=
  py.site (u+1) = Sibling px u ∨ Sibling py u = Sibling px u

theorem resolves_P (k : Fin 3) (x y : Ticket) (u : ℕ) (h : resolves k x y u) :
    resolvesP (Event.path k y) (Event.path k x) u := by
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Halving modulo 2049: `2 D ≡ c` with `|c| ≤ 1` puts `D` in `{0, 1024, 1025}` modulo 2049. -/
theorem half_mod (D c : ℤ) (hD1 : -2048 ≤ D) (hD2 : D ≤ 2048) (hc1 : -1 ≤ c) (hc2 : c ≤ 1)
    (h : (2*D - c) % 2049 = 0) :
    D % 2049 = 0 ∨ (D - 1024) % 2049 = 0 ∨ (D - 1025) % 2049 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, 2*D - c = 2049 * j := ⟨(2*D - c) / 2049, by omega⟩
  have hj1 : -2 ≤ j := by omega
  have hj2 : j ≤ 2 := by omega
  interval_cases j <;> omega

/-- A resolution puts the offset in `{0, 1024, 1025}`. -/
theorem resolvesP_off (py px : Path) (u : ℕ) (h : resolvesP py px u) :
    OffBy (py.site u) (px.site u) 0 ∨ OffBy (py.site u) (px.site u) 1024 ∨
      OffBy (py.site u) (px.site u) 1025 := by
  have hy := (py.site u).isLt
  have hx := (px.site u).isLt
  have b1 := Bool.toNat_le (py.dir u)
  have b2 := Bool.toNat_le (px.dir u)
  have n1 := toNat_not_add (py.dir u)
  have n2 := toNat_not_add (px.dir u)
  unfold OffBy
  rcases h with h | h
  · rw [py.follows u] at h
    have v : (step (py.site u) (py.dir u)).val = (step (px.site u) (!(px.dir u))).val :=
      congrArg Fin.val h
    rw [step_val, step_val] at v
    have := half_mod ((py.site u).val - (px.site u).val)
      ((!(px.dir u)).toNat - (py.dir u).toNat) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · have v : (step (py.site u) (!(py.dir u))).val = (step (px.site u) (!(px.dir u))).val :=
      congrArg Fin.val h
    rw [step_val, step_val] at v
    have := half_mod ((py.site u).val - (px.site u).val)
      ((!(px.dir u)).toNat - (!(py.dir u)).toNat) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

/-- While `K ≤ 1024` the invariant excludes a resolution and a companion. -/
theorem off_inert (py px : Path) (u : ℕ) {E K : ℤ} (h : OffBy (py.site u) (px.site u) E)
    (g : OffGood K E) (hK : K ≤ 1024) :
    ¬ resolvesP py px u ∧ py.site u ≠ px.site u := by
  unfold OffGood at g
  refine ⟨fun hr => ?_, fun e => ?_⟩
  · rcases resolvesP_off py px u hr with a | a | a <;> unfold OffBy at h a <;> omega
  · unfold OffBy at h
    rw [e] at h
    omega

/-- The invariant propagates along the two walks, `K` doubling per day. -/
theorem off_forward (py px : Path) (s : ℕ) {E K : ℤ} (h : OffBy (py.site s) (px.site s) E)
    (g : OffGood K E) :
    ∀ m : ℕ, ∃ E', OffBy (py.site (s+m)) (px.site (s+m)) E' ∧ OffGood (2^m * K) E' := by
  intro m
  induction m with
  | zero => exact ⟨E, by simpa using h, by simpa using g⟩
  | succ m ih =>
    obtain ⟨E', h', g'⟩ := ih
    refine ⟨2*E' + (py.dir (s+m)).toNat - (px.dir (s+m)).toNat, ?_, ?_⟩
    · rw [show s + (m+1) = s + m + 1 by omega, py.follows, px.follows]
      exact offBy_step _ _ h'
    · rw [show (2:ℤ)^(m+1) * K = 2 * (2^m * K) by ring]
      exact offGood_step _ _ g'

/-- A depth-`l` cone node of day `t` has offset invariant `K = 2^(l+1)` against the target on its date. -/
theorem cone_off (px : Path) (t : ℕ) {l : ℕ} {N : Site} (hN : ConeDesc (Sibling px t) l N) :
    ∃ E, OffBy N (px.site (t+1+l)) E ∧ OffGood (2^(l+1)) E := by
  induction hN with
  | root =>
    refine ⟨1 - 2 * ((px.dir t).toNat : ℤ), ?_, ?_⟩
    · have := (px.site t).isLt
      have := Bool.toNat_le (px.dir t)
      have := toNat_not_add (px.dir t)
      unfold OffBy
      rw [show t + 1 + 0 = t + 1 by omega, px.follows]
      show (((step (px.site t) (!(px.dir t))).val : ℤ) - (step (px.site t) (px.dir t)).val - _) % 2049 = 0
      rw [step_val, step_val]
      omega
    · have := Bool.toNat_le (px.dir t)
      unfold OffGood
      omega
  | @child l N b _ ih =>
    obtain ⟨E, h, g⟩ := ih
    refine ⟨2*E + b.toNat - (px.dir (t+1+l)).toNat, ?_, ?_⟩
    · rw [show t + 1 + (l+1) = t + 1 + l + 1 by omega, px.follows]
      exact offBy_step _ _ h
    · rw [show (2:ℤ)^(l+1+1) = 2 * 2^(l+1) by ring]
      exact offGood_step _ _ g

theorem two_pow_le {a b : ℕ} (h : a ≤ b) : (2:ℤ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) h

/-! ### Pins -/

/-- A helper Visited at a depth-`l` node of the target's day-`t` cone is inert from the pin date to `t + 10`. -/
theorem visited_pin (k : Fin 3) (x y : Ticket) (t l : ℕ)
    (hpin : ConeNode k x t l ((Event.path k y).site (t+1+l))) :
    ∀ u, t+1+l ≤ u → u ≤ t+10 →
      ¬ resolves k x y u ∧ (Event.path k y).site u ≠ (Event.path k x).site u := by
  intro u hu hu'
  obtain ⟨E, h, g⟩ := cone_off (Event.path k x) t hpin
  obtain ⟨E', h', g'⟩ := off_forward (Event.path k y) (Event.path k x) (t+1+l) h g (u - (t+1+l))
  rw [show t + 1 + l + (u - (t+1+l)) = u by omega] at h'
  have hK : (2:ℤ)^(u - (t+1+l)) * 2^(l+1) ≤ 1024 := by
    rw [← pow_add]
    exact (two_pow_le (show u - (t+1+l) + (l+1) ≤ 10 by omega)).trans (by norm_num)
  obtain ⟨a, c⟩ := off_inert (Event.path k y) (Event.path k x) u h' g' hK
  exact ⟨fun r => a (resolves_P k x y u r), c⟩

/-- A helper that Sends on date `t+l` to a depth-`l` node of the day-`t` cone, and is not on the target's
site the next day, is inert from that next day to `t + 9`. -/
theorem sent_pin_at (k : Fin 3) (x y : Ticket) (t l : ℕ) {N : Site} (hN : ConeNode k x t l N)
    (hs : step ((Event.path k y).site (t+l)) (!((Event.path k y).dir (t+l))) = N)
    (hnc : (Event.path k y).site (t+1+l) ≠ (Event.path k x).site (t+1+l)) :
    ∀ u, t+1+l ≤ u → u ≤ t+9 →
      ¬ resolves k x y u ∧ (Event.path k y).site u ≠ (Event.path k x).site u := by
  intro u hu hu'
  obtain ⟨E, h, g⟩ := cone_off (Event.path k x) t hN
  set py := Event.path k y
  set px := Event.path k x
  have hy := (py.site (t+l)).isLt
  have hN' := N.isLt
  have hx := (px.site (t+1+l)).isLt
  have hy2 : py.site (t+1+l) = step (py.site (t+l)) (py.dir (t+l)) := by
    rw [show t + 1 + l = t + l + 1 by omega]
    exact py.follows _
  -- the helper stands next to the node: offset `E + (2b - 1)` against the target
  have h0 : OffBy (py.site (t+1+l)) (px.site (t+1+l)) (E + 2 * ((py.dir (t+l)).toNat : ℤ) - 1) := by
    have v := congrArg Fin.val hs
    have w := congrArg Fin.val hy2
    rw [step_val] at v w
    have := Bool.toNat_le (py.dir (t+l))
    have := toNat_not_add (py.dir (t+l))
    unfold OffBy at h ⊢
    omega
  have g0 : OffGood (2^(l+1) + 1) (E + 2 * ((py.dir (t+l)).toNat : ℤ) - 1) := by
    have hz : E + 2 * ((py.dir (t+l)).toNat : ℤ) - 1 ≠ 0 := by
      intro z
      apply hnc
      apply Fin.ext
      unfold OffBy at h0
      rw [z] at h0
      have := (py.site (t+1+l)).isLt
      omega
    unfold OffGood at g ⊢
    have hb : ((py.dir (t+l)).toNat : ℤ) ≤ 1 := by cases py.dir (t+l) <;> simp
    have hb0 : (0:ℤ) ≤ (py.dir (t+l)).toNat := by positivity
    omega
  obtain ⟨E', h', g'⟩ := off_forward py px (t+1+l) h0 g0 (u - (t+1+l))
  rw [show t + 1 + l + (u - (t+1+l)) = u by omega] at h'
  have hK : (2:ℤ)^(u - (t+1+l)) * (2^(l+1) + 1) ≤ 1024 := by
    have p1 : (1:ℤ) ≤ 2^(l+1) := one_le_pow₀ (by norm_num)
    have p2 : (0:ℤ) ≤ 2^(u - (t+1+l)) := by positivity
    have p3 : (2:ℤ)^(u - (t+1+l)) * 2^(l+1) ≤ 2^9 := by
      rw [← pow_add]
      exact two_pow_le (by omega)
    have p4 : (2:ℤ)^(u - (t+1+l)) ≤ 2^(u - (t+1+l)) * 2^(l+1) := le_mul_of_one_le_right p2 p1
    nlinarith
  obtain ⟨a, c⟩ := off_inert py px u h' g' hK
  exact ⟨fun r => a (resolves_P k x y u r), c⟩

/-- A helper that Sends on date `t+1+l` to a depth-`(l+1)` node of the day-`t` cone, and is not on the target's
site the next day, is inert from that next day to `t + 9`. -/
theorem sent_pin (k : Fin 3) (x y : Ticket) (t l : ℕ) {N : Site} (hN : ConeNode k x t (l+1) N)
    (hs : step ((Event.path k y).site (t+1+l)) (!((Event.path k y).dir (t+1+l))) = N)
    (hnc : (Event.path k y).site (t+2+l) ≠ (Event.path k x).site (t+2+l)) :
    ∀ u, t+2+l ≤ u → u ≤ t+9 →
      ¬ resolves k x y u ∧ (Event.path k y).site u ≠ (Event.path k x).site u := by
  intro u hu hu'
  rw [show t + 1 + l = t + (l+1) by omega] at hs
  rw [show t + 2 + l = t + 1 + (l+1) by omega] at hnc
  exact sent_pin_at k x y t (l+1) hN hs hnc u (by omega) hu'

/-- **Pins are inert for the rest of the block.**  A helper pinned on date `s` to day `t0 + d`'s cone
(Visited at depth `l`, or standing next to a depth-`(l+1)` node it was Sent to), and not on the target's site on
date `s`, neither Direct-resolves nor stands on the target's site on any date `s ≤ u ≤ t0 + 4`. -/
theorem pin_offset (k : Fin 3) (x y : Ticket) (t0 : ℕ) (d : Fin 4) (l s : ℕ)
    (hpin : (s = t0 + d.val + 1 + l ∧ ConeNode k x (t0 + d.val) l ((Event.path k y).site s)) ∨
      (s = t0 + d.val + 2 + l ∧ ∃ N, ConeNode k x (t0 + d.val) (l+1) N ∧
        step ((Event.path k y).site (s-1)) (!((Event.path k y).dir (s-1))) = N))
    (hnc : (Event.path k y).site s ≠ (Event.path k x).site s) :
    ∀ u, s ≤ u → u ≤ t0 + 4 →
      ¬ resolves k x y u ∧ (Event.path k y).site u ≠ (Event.path k x).site u := by
  intro u hu hu'
  rcases hpin with ⟨rfl, hp⟩ | ⟨rfl, N, hN, hs⟩
  · exact visited_pin k x y (t0 + d.val) l hp u hu (by omega)
  · rw [show t0 + d.val + 2 + l - 1 = t0 + d.val + 1 + l by omega] at hs
    exact sent_pin k x y (t0 + d.val) l hN hs hnc u hu (by omega)

/-- **A resolver is inert for the rest of the block.**  A helper that Direct-resolves day `t0 + d` and is not on
the target's site the next day neither Direct-resolves a later day nor stands on the target's site up to `t0 + 4`.
Visited branch: the depth-0 Visited pin; GoodSend branch: the depth-0 Sent pin. -/
theorem resolved_inert (k : Fin 3) (x y : Ticket) (t0 : ℕ) (d : Fin 4)
    (hr : resolves k x y (t0 + d.val))
    (hnc : (Event.path k y).site (t0 + d.val + 1) ≠ (Event.path k x).site (t0 + d.val + 1)) :
    ∀ u, t0 + d.val < u → u ≤ t0 + 4 →
      ¬ resolves k x y u ∧ (Event.path k y).site u ≠ (Event.path k x).site u := by
  intro u hu hu'
  rcases hr with h | ⟨h, -⟩
  · have hp : ConeNode k x (t0 + d.val) 0 ((Event.path k y).site (t0 + d.val + 1 + 0)) := by
      rw [show t0 + d.val + 1 + 0 = t0 + d.val + 1 by omega, h]
      exact ConeDesc.root
    exact visited_pin k x y (t0 + d.val) 0 hp u (by omega) (by omega)
  · have hs : step ((Event.path k y).site (t0 + d.val + 0)) (!((Event.path k y).dir (t0 + d.val + 0))) =
        Sibling (Event.path k x) (t0 + d.val) := h
    exact sent_pin_at k x y (t0 + d.val) 0 ConeDesc.root hs hnc u (by omega) (by omega)

#print axioms joined_two_witnesses
#print axioms cone_two_helpers
#print axioms visited_pin
#print axioms sent_pin
#print axioms pin_offset
#print axioms resolved_inert
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
