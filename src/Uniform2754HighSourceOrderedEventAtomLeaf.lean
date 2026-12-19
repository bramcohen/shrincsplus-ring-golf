import Uniform2754HighSourceOrderedEventGuardBase
/-!
The atom-state leaf of the tail (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

For a helper that is OFF the target's site at date 44 (`a.x != b.x`), the Guard atom `R` excludes `S` and `T`; `S` and `T` may hold together (offsets 1024 / 1025: certified by `Uniform2754OrderedAtomExclusion*.py`).
* `guard_R_S_excl`, `guard_R_T_excl` : pure `step` arithmetic (`omega` after case split on the four turn bits; the word conditions are dropped, the exclusion holds disjunct by disjunct).
* `mem_atomSet_*` : membership in `atomSet`.
* `atomSet_offsite` : for an off-site helper `atomSet` is one of `empty, {R}, {S}, {T}, {S, T}`.
* `prob_atoms_zero` : so a slot whose helpers are all off the site at 44 puts no mass on the other atom sets (the zero entries of the model law `nuB`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- The step as an equation in `ZMod 2049`. -/
theorem step_cast (s : Site) (b : Bool) :
    ((step s b).val : ZMod 2049) = 2 * (s.val : ZMod 2049) + ((b.toNat : ℤ) : ZMod 2049) := by
  unfold step
  simp [ZMod.natCast_mod]

theorem lin1 {s t : Site} {b c : Bool} (h : step s b = step t c) :
    2 * (s.val : ZMod 2049) + ((b.toNat : ℤ) : ZMod 2049) =
      2 * (t.val : ZMod 2049) + ((c.toNat : ℤ) : ZMod 2049) := by
  rw [← step_cast, ← step_cast, h]

theorem lin2 {s t : Site} {a b c d : Bool} (h : step (step s a) b = step (step t c) d) :
    4 * (s.val : ZMod 2049) + 2 * ((a.toNat : ℤ) : ZMod 2049) + ((b.toNat : ℤ) : ZMod 2049) =
      4 * (t.val : ZMod 2049) + 2 * ((c.toNat : ℤ) : ZMod 2049) + ((d.toNat : ℤ) : ZMod 2049) := by
  have h' := lin1 h
  simp only [step_cast] at h'
  linear_combination h'

/-- Two equal-looking linear conditions: the combination is a small integer that vanishes in `ZMod 2049`. -/
theorem key_zero (A B : ZMod 2049) (r1 r2 s1 s2 s3 s4 : ℤ)
    (hR : 2 * A + (r1 : ZMod 2049) = 2 * B + (r2 : ZMod 2049))
    (hS : 4 * A + 2 * (s1 : ZMod 2049) + (s2 : ZMod 2049) =
      4 * B + 2 * (s3 : ZMod 2049) + (s4 : ZMod 2049))
    (hb : -20 < 2 * s1 + s2 - 2 * r1 - 2 * s3 - s4 + 2 * r2 ∧
      2 * s1 + s2 - 2 * r1 - 2 * s3 - s4 + 2 * r2 < 20) :
    2 * s1 + s2 - 2 * r1 - 2 * s3 - s4 + 2 * r2 = 0 := by
  have h : ((2 * s1 + s2 - 2 * r1 - 2 * s3 - s4 + 2 * r2 : ℤ) : ZMod 2049) = 0 := by
    push_cast
    linear_combination hS - 2 * hR
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp h
  omega

/-- Equal doubled difference of two sites that agree: the sites agree. -/
theorem site_eq_of_two (A B : Site) (r1 r2 : ℤ) (h : 2 * (A.val : ZMod 2049) + (r1 : ZMod 2049) =
    2 * (B.val : ZMod 2049) + (r2 : ZMod 2049)) (hr : r1 = r2) : A = B := by
  subst hr
  have h1 : (2 : ZMod 2049) * ((A.val : ZMod 2049) - (B.val : ZMod 2049)) = 0 := by
    linear_combination h
  have h2 : (A.val : ZMod 2049) = (B.val : ZMod 2049) := by
    have h3 : (1025 : ZMod 2049) * (2 * ((A.val : ZMod 2049) - (B.val : ZMod 2049))) = 0 := by
      rw [h1]; ring
    have h4 : (1025 : ZMod 2049) * 2 = 1 := by decide
    have h5 : ((A.val : ZMod 2049) - (B.val : ZMod 2049)) = 0 := by
      calc ((A.val : ZMod 2049) - (B.val : ZMod 2049))
          = (1025 * 2) * ((A.val : ZMod 2049) - (B.val : ZMod 2049)) := by rw [h4]; ring
        _ = 1025 * (2 * ((A.val : ZMod 2049) - (B.val : ZMod 2049))) := by ring
        _ = 0 := h3
    exact sub_eq_zero.mp h5
  have h6 := (ZMod.natCast_eq_natCast_iff' A.val B.val 2049).mp h2
  rw [Nat.mod_eq_of_lt A.isLt, Nat.mod_eq_of_lt B.isLt] at h6
  exact Fin.ext h6

theorem bits_R_S : ∀ ua va ub vb ra sb : Bool, (ra = ua ∨ ra = !ua) → (sb = va ∨ sb = !va) →
    (2 * (ua.toNat : ℤ) + sb.toNat - 2 * ra.toNat - 2 * ub.toNat - (!vb).toNat + 2 * (!ub).toNat = 0 →
      (ra.toNat : ℤ) = (!ub).toNat) := by
  decide

theorem bits_R_T : ∀ ua va ub vb ra sb : Bool, (ra = ua ∨ ra = !ua) → (sb = va ∨ sb = !va) →
    (2 * (ua.toNat : ℤ) + sb.toNat - 2 * ra.toNat - 2 * ub.toNat - vb.toNat + 2 * (!ub).toNat = 0 →
      (ra.toNat : ℤ) = (!ub).toNat) := by
  decide

theorem bits_bound (a b c d e f : Bool) :
    -20 < 2 * (a.toNat : ℤ) + b.toNat - 2 * c.toNat - 2 * d.toNat - e.toNat + 2 * f.toNat ∧
      2 * (a.toNat : ℤ) + b.toNat - 2 * c.toNat - 2 * d.toNat - e.toNat + 2 * f.toNat < 20 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem guard_R_S_excl (a b : End) (hx : a.x ≠ b.x) : ¬ (GuardR a b ∧ GuardS a b) := by
  rintro ⟨hR, hS⟩
  rcases a with ⟨xa, ua, va, wa⟩
  rcases b with ⟨xb, ub, vb, wb⟩
  have hx' : xa ≠ xb := hx
  obtain ⟨ra, hra, hR1⟩ : ∃ ra : Bool, (ra = ua ∨ ra = !ua) ∧ step xa ra = step xb (!ub) := by
    rcases hR with h | ⟨h, _⟩
    · exact ⟨ua, Or.inl rfl, h⟩
    · exact ⟨!ua, Or.inr rfl, h⟩
  obtain ⟨sb, hsb, hS1⟩ : ∃ sb : Bool, (sb = va ∨ sb = !va) ∧
      step (step xa ua) sb = step (step xb ub) (!vb) := by
    rcases hS with h | ⟨h, _⟩
    · exact ⟨va, Or.inl rfl, h⟩
    · exact ⟨!va, Or.inr rfl, h⟩
  have e1 := lin1 hR1
  have e2 := lin2 hS1
  have hk := key_zero _ _ _ _ _ _ _ _ e1 e2 (bits_bound _ _ _ _ _ _)
  have hr := bits_R_S ua va ub vb ra sb hra hsb hk
  exact hx' (site_eq_of_two xa xb _ _ e1 hr)

theorem guard_R_T_excl (a b : End) (hx : a.x ≠ b.x) : ¬ (GuardR a b ∧ GuardT a b) := by
  rintro ⟨hR, hT⟩
  rcases a with ⟨xa, ua, va, wa⟩
  rcases b with ⟨xb, ub, vb, wb⟩
  have hx' : xa ≠ xb := hx
  obtain ⟨ra, hra, hR1⟩ : ∃ ra : Bool, (ra = ua ∨ ra = !ua) ∧ step xa ra = step xb (!ub) := by
    rcases hR with h | ⟨h, _⟩
    · exact ⟨ua, Or.inl rfl, h⟩
    · exact ⟨!ua, Or.inr rfl, h⟩
  obtain ⟨sb, hsb, hT1⟩ : ∃ sb : Bool, (sb = va ∨ sb = !va) ∧
      step (step xa ua) sb = step (step xb ub) vb := by
    rcases hT with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨va, Or.inl rfl, h⟩
    · exact ⟨!va, Or.inr rfl, h⟩
  have e1 := lin1 hR1
  have e2 := lin2 hT1
  have hk := key_zero _ _ _ _ _ _ _ _ e1 e2 (bits_bound _ _ _ _ _ _)
  have hr := bits_R_T ua va ub vb ra sb hra hsb hk
  exact hx' (site_eq_of_two xa xb _ _ e1 hr)

variable (k : Fin 3) (x : Ticket)

theorem mem_atomSet_S (y : Ticket) :
    (0 : Fin 3) ∈ atomSet k x y ↔ GuardS (Event.terminal k y) (Event.terminal k x) := by
  simp [atomSet]

theorem mem_atomSet_T (y : Ticket) :
    (1 : Fin 3) ∈ atomSet k x y ↔ GuardT (Event.terminal k y) (Event.terminal k x) := by
  simp [atomSet]

theorem mem_atomSet_R (y : Ticket) :
    (2 : Fin 3) ∈ atomSet k x y ↔ GuardR (Event.terminal k y) (Event.terminal k x) := by
  simp [atomSet]

/-- Off the site at date 44, the atom `R` excludes `S` and `T`. -/
theorem atomSet_offsite (y : Ticket)
    (hoff : (Event.terminal k y).x ≠ (Event.terminal k x).x) :
    (2 : Fin 3) ∈ atomSet k x y → (0 : Fin 3) ∉ atomSet k x y ∧ (1 : Fin 3) ∉ atomSet k x y := by
  intro hR
  rw [mem_atomSet_R] at hR
  refine ⟨fun hS => ?_, fun hT => ?_⟩
  · rw [mem_atomSet_S] at hS
    exact guard_R_S_excl _ _ hoff ⟨hR, hS⟩
  · rw [mem_atomSet_T] at hT
    exact guard_R_T_excl _ _ hoff ⟨hR, hT⟩

/-- The sets of atoms an off-site helper cannot supply carry no mass. -/
theorem prob_atoms_zero {Hi : Ticket → Prop} (s : Finset (Fin 3))
    (hbad : (2 : Fin 3) ∈ s ∧ ((0 : Fin 3) ∈ s ∨ (1 : Fin 3) ∈ s))
    (hoff : ∀ y, Hi y → (Event.terminal k y).x ≠ (Event.terminal k x).x) :
    probability (fun y => Hi y ∧ atomSet k x y = s) = 0 := by
  refine prob_zero _ fun y hy => ?_
  obtain ⟨hH, hs⟩ := hy
  have h2 : (2 : Fin 3) ∈ atomSet k x y := by rw [hs]; exact hbad.1
  obtain ⟨h0, h1⟩ := atomSet_offsite k x y (hoff y hH) h2
  rcases hbad.2 with h | h
  · exact h0 (by rw [hs]; exact h)
  · exact h1 (by rw [hs]; exact h)

#print axioms guard_R_S_excl
#print axioms guard_R_T_excl
#print axioms prob_atoms_zero
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
