import Alias29ContactsRepair
/-!
Departed-helper geometry at path level (danieljperry-c2, CH46).  No `sorry`.  Additive.

Two walks on `Site = Fin 2049`, `step s c = (2 s + c) mod 2049`: the helper `a` (sites `sa`, directions `da`)
and the target `b` (`sb`, `db`), each with `s (t+1) = step (s t) (d t)` (`Contacts.Path.follows`); stated on the
bare functions so that this file needs only `Alias29Core`.  The target's sibling is `step (sb t) (!(db t))`
(`Contacts.Sibling`).
The integer offset `off a b t = site a t - site b t` obeys `off (t+1) ≡ 2 off t + δ t (mod 2049)` with
`δ t = dir a t - dir b t ∈ {-1, 0, 1}` (`off_succ`).  If `a` stands on `b`'s site at `ref` and is off it at
`ref + 1` (a departure), then at every date `ref + n`, `n ≥ 1`, the offset is congruent to some `E` with
`1 ≤ |E| < 2^n` (`departed_bound`): `E = δ ref = ±1` at `n = 1`, and `E ↦ 2 E + δ` keeps `1 ≤ |E|` and
`|E| < 2^n`.  So, for `ref < t ≤ ref + 10` (`2^(t - ref) ≤ 1024`):

* `2 off t` is never `≡ -1, 0, 1`, which both `Direct` readings need: `a` does not stand on `Sibling b t` at
  `t + 1` (`departed_not_visit`), and `Sibling a t ≠ Sibling b t` (`departed_not_send`);
* `a` is not on `b`'s site at `t + 1` (`departed_off`, which holds up to `t + 1 = ref + 11`);
* `a`'s site at `t` is `Reach b ref t`: offset `≡ E`, `1 ≤ |E| < 2^(t - ref)` (`departed_reach`); a site whose
  offset to `b` is `≡ 1024` or `≡ 1025` (an alias offset) is not `Reach b ref t` for `t ≤ ref + 10`
  (`not_reach_alias`).
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.DepartedGeo
open _root_.Short2755.Primary.RootGame.Alias29

theorem step_val (s : Site) (c : Bool) :
    ∃ q : ℤ, ((step s c).val : ℤ) = 2 * (s.val : ℤ) + (c.toNat : ℤ) - 2049 * q := by
  refine ⟨((2 * s.val + c.toNat) / 2049 : ℕ), ?_⟩
  have h := Nat.div_add_mod (2 * s.val + c.toNat) 2049
  simp only [step]
  omega

theorem toNat_le (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide

theorem not_toNat (c : Bool) : (((!c).toNat : ℕ) : ℤ) = 1 - (c.toNat : ℤ) := by cases c <;> rfl

/-- Two equal steps: `2 (s - s') ≡ c' - c (mod 2049)`. -/
theorem step_eq {s s' : Site} {c c' : Bool} (h : step s c = step s' c') :
    ∃ q : ℤ, 2 * ((s.val : ℤ) - s'.val) = (c'.toNat : ℤ) - c.toNat + 2049 * q := by
  obtain ⟨q, hq⟩ := step_val s c
  obtain ⟨q', hq'⟩ := step_val s' c'
  have : ((step s c).val : ℤ) = ((step s' c').val : ℤ) := by rw [h]
  exact ⟨q - q', by omega⟩

variable (sa sb : ℕ → Site) (da db : ℕ → Bool)
  (fa : ∀ t, sa (t + 1) = step (sa t) (da t)) (fb : ∀ t, sb (t + 1) = step (sb t) (db t))

/-- The integer offset of the helper against the target at date `t`. -/
def off (t : ℕ) : ℤ := ((sa t).val : ℤ) - ((sb t).val : ℤ)

include fa fb in
theorem off_succ (t : ℕ) :
    ∃ q : ℤ, off sa sb (t + 1) = 2 * off sa sb t + ((da t).toNat : ℤ) - (db t).toNat + 2049 * q := by
  obtain ⟨q, hq⟩ := step_val (sa t) (da t)
  obtain ⟨q', hq'⟩ := step_val (sb t) (db t)
  refine ⟨q' - q, ?_⟩
  unfold off
  rw [fa t, fb t]
  omega

theorem site_eq_of_off {t : ℕ} {Q : ℤ} (h : off sa sb t = 2049 * Q) : sa t = sb t := by
  have ha := (sa t).isLt
  have hb := (sb t).isLt
  unfold off at h
  apply Fin.ext
  have : Q = 0 := by omega
  subst this
  omega

include fa fb in
/-- The departed invariant: after a departure at `ref`, the offset at `ref + n` is `≡ E` with `1 ≤ |E| < 2^n`. -/
theorem departed_bound (ref : ℕ) (h0 : sa ref = sb ref) (h1 : sa (ref + 1) ≠ sb (ref + 1)) :
    ∀ n, 1 ≤ n → ∃ E Q : ℤ, off sa sb (ref + n) = E + 2049 * Q ∧
      ((1 ≤ E ∧ E < 2 ^ n) ∨ (-2 ^ n < E ∧ E ≤ -1)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨q, hq⟩ := off_succ sa sb da db fa fb ref
      have hz : off sa sb ref = 0 := by unfold off; rw [h0]; ring
      have ca := toNat_le (da ref)
      have cb := toNat_le (db ref)
      refine ⟨((da ref).toNat : ℤ) - (db ref).toNat, q, by simpa [hz] using hq, ?_⟩
      have hne : ((da ref).toNat : ℤ) - (db ref).toNat ≠ 0 := by
        intro h
        apply h1
        exact site_eq_of_off sa sb (Q := q) (by rw [hq, hz]; omega)
      norm_num
      omega
    · obtain ⟨E, Q, hE, hb⟩ := ih hpos
      obtain ⟨q, hq⟩ := off_succ sa sb da db fa fb (ref + n)
      have ca := toNat_le (da (ref + n))
      have cb := toNat_le (db (ref + n))
      refine ⟨2 * E + ((da (ref + n)).toNat : ℤ) - (db (ref + n)).toNat, 2 * Q + q, ?_, ?_⟩
      · rw [show ref + (n + 1) = ref + n + 1 by omega, hq, hE]; ring
      · rw [pow_succ]
        have : (0 : ℤ) < 2 ^ n := by positivity
        omega

include fa fb in
/-- `2 off t` is not `≡ -1, 0, 1` for `ref < t ≤ ref + 10`. -/
theorem departed_double (ref : ℕ) (h0 : sa ref = sb ref) (h1 : sa (ref + 1) ≠ sb (ref + 1))
    (t : ℕ) (ht : ref < t) (ht' : t ≤ ref + 10)
    (c q : ℤ) (hc : -1 ≤ c ∧ c ≤ 1) (h : 2 * off sa sb t = c + 2049 * q) : False := by
  obtain ⟨E, Q, hE, hb⟩ := departed_bound sa sb da db fa fb ref h0 h1 (t - ref) (by omega)
  rw [show ref + (t - ref) = t by omega] at hE
  have hp : (2 : ℤ) ^ (t - ref) ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hp
  have key : 2 * E - c = 2049 * (q - 2 * Q) := by rw [hE] at h; linarith
  generalize q - 2 * Q = m at key
  rcases lt_trichotomy m 0 with hm | hm | hm
  · omega
  · subst hm; omega
  · omega

include fa fb in
/-- The helper does not stand on the target's sibling at `t + 1` (the `Visited` reading). -/
theorem departed_not_visit (ref : ℕ) (h0 : sa ref = sb ref) (h1 : sa (ref + 1) ≠ sb (ref + 1))
    (t : ℕ) (ht : ref < t) (ht' : t ≤ ref + 10) :
    sa (t + 1) ≠ step (sb t) (!(db t)) := by
  intro h
  rw [fa t] at h
  obtain ⟨q, hq⟩ := step_eq h
  rw [not_toNat] at hq
  have ca := toNat_le (da t)
  have cb := toNat_le (db t)
  exact departed_double sa sb da db fa fb ref h0 h1 t ht ht' (1 - (db t).toNat - (da t).toNat) q
    (by omega) (by unfold off; omega)

include fa fb in
/-- The helper's sibling is not the target's sibling (the `GoodSend` reading). -/
theorem departed_not_send (ref : ℕ) (h0 : sa ref = sb ref) (h1 : sa (ref + 1) ≠ sb (ref + 1))
    (t : ℕ) (ht : ref < t) (ht' : t ≤ ref + 10) :
    step (sa t) (!(da t)) ≠ step (sb t) (!(db t)) := by
  intro h
  obtain ⟨q, hq⟩ := step_eq h
  rw [not_toNat, not_toNat] at hq
  have ca := toNat_le (da t)
  have cb := toNat_le (db t)
  exact departed_double sa sb da db fa fb ref h0 h1 t ht ht' ((da t).toNat - (db t).toNat) q
    (by omega) (by unfold off; omega)

include fa fb in
/-- Off the target's site at `t + 1` for `ref ≤ t ≤ ref + 10`. -/
theorem departed_off (ref : ℕ) (h0 : sa ref = sb ref) (h1 : sa (ref + 1) ≠ sb (ref + 1))
    (t : ℕ) (ht : ref ≤ t) (ht' : t ≤ ref + 10) :
    sa (t + 1) ≠ sb (t + 1) := by
  intro h
  obtain ⟨E, Q, hE, hb⟩ := departed_bound sa sb da db fa fb ref h0 h1 (t + 1 - ref) (by omega)
  rw [show ref + (t + 1 - ref) = t + 1 by omega] at hE
  have hz : off sa sb (t + 1) = 0 := by unfold off; rw [h]; ring
  have hp : (2 : ℤ) ^ (t + 1 - ref) ≤ 2 ^ 11 := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hp
  omega

/-- The sites a helper departed at `ref` can occupy at date `t`: offset to the target's site `sb t`
congruent to `E`, `1 ≤ |E| < 2^(t - ref)`. -/
def Reach (ref t : ℕ) (s : Site) : Prop :=
  ∃ E Q : ℤ, (s.val : ℤ) - (sb t).val = E + 2049 * Q ∧
    ((1 ≤ E ∧ E < 2 ^ (t - ref)) ∨ (-2 ^ (t - ref) < E ∧ E ≤ -1))

include fa fb in
theorem departed_reach (ref : ℕ) (h0 : sa ref = sb ref) (h1 : sa (ref + 1) ≠ sb (ref + 1))
    (t : ℕ) (ht : ref < t) : Reach sb ref t (sa t) := by
  obtain ⟨E, Q, hE, hb⟩ := departed_bound sa sb da db fa fb ref h0 h1 (t - ref) (by omega)
  rw [show ref + (t - ref) = t by omega] at hE
  exact ⟨E, Q, hE, hb⟩

/-- A site at an alias offset (`≡ 1024` or `≡ 1025` against the target) is out of reach up to `ref + 10`. -/
theorem not_reach_alias (ref t : ℕ) (ht' : t ≤ ref + 10) (s : Site)
    (h : ∃ Q : ℤ, (s.val : ℤ) - (sb t).val = 1024 + 2049 * Q ∨
      (s.val : ℤ) - (sb t).val = 1025 + 2049 * Q) : ¬ Reach sb ref t s := by
  rintro ⟨E, Q, hE, hb⟩
  obtain ⟨Q', hQ'⟩ := h
  have hp : (2 : ℤ) ^ (t - ref) ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hp
  omega

#print axioms departed_not_visit
#print axioms departed_not_send
#print axioms departed_off
#print axioms departed_reach
#print axioms not_reach_alias

end Short2755.Primary.RootGame.Alias29.Contacts.DepartedGeo
