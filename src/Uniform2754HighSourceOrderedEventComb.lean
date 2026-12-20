import Alias29ContactsRepair
/-!
The comb (rabatelr-1, CH47, for the V-first recursion).  No `sorry`.  Additive.

`visited_joined` : a helper on the node `x` at date `t` makes `x` `Joined` at every depth.  At each date it turns to one
kid and sends the other (`Sent`), and the kid it walks onto is again `Visited`, down to the leaves.  So in the V-first
recursion an open node with a helper on it is cut as one `Visited` cell and nothing below it is required.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

theorem visited_joined {H : Type} (p : Tapes H) :
    ∀ n t x, Visited p t x → Joined p n t x := by
  intro n
  induction n with
  | zero => intro t x hv; exact hv
  | succ n ih =>
    intro t x hv b
    obtain ⟨h, hx⟩ := hv
    by_cases hb : p.dir h t = b
    · left
      refine ih (t + 1) (step x b) ⟨h, ?_⟩
      rw [p.follows h t, hx, hb]
    · right
      refine ⟨h, ?_⟩
      have e : (!(p.dir h t)) = b := by
        cases h1 : p.dir h t <;> cases b <;> simp_all
      rw [hx, e]

/-- A kid `c` is closed at date `t` (sent at `t` or visited at `t+1`) exactly when some helper is at a parent of `c` at
`t`: its turn either sends `c` or walks onto it.  This is the per-kid event of the V-first leaf, read as one Visited
cell at the parent. -/
theorem closed_iff_parent {H : Type} (p : Tapes H) (t : ℕ) (c : Site) :
    (Sent p t c ∨ Visited p (t + 1) c) ↔ ∃ h, ∃ b, step (p.pos h t) b = c := by
  constructor
  · rintro (⟨h, hh⟩ | ⟨h, hh⟩)
    · exact ⟨h, _, hh⟩
    · exact ⟨h, p.dir h t, by rw [← p.follows h t]; exact hh⟩
  · rintro ⟨h, b, hb⟩
    by_cases e : p.dir h t = b
    · right
      exact ⟨h, by rw [p.follows h t, e]; exact hb⟩
    · left
      refine ⟨h, ?_⟩
      have e' : (!(p.dir h t)) = b := by
        cases h1 : p.dir h t <;> cases b <;> simp_all
      rw [e']
      exact hb

theorem step_cancel (b : Bool) {s s' : Site} (h : step s b = step s' b) : s = s' := by
  have h1 : (2 * s.val + b.toNat) % 2049 = (2 * s'.val + b.toNat) % 2049 := Fin.val_eq_of_eq h
  have h2 : 2 * s.val ≡ 2 * s'.val [MOD 2049] := Nat.ModEq.add_right_cancel' b.toNat h1
  have h3 : s.val ≡ s'.val [MOD 2049] := Nat.ModEq.cancel_left_of_coprime (by norm_num) h2
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h3 s.isLt s'.isLt)

/-- The V-first leaf cell.  If the open set `Z` is unvisited at `t`, a kid `c` of `z ∈ Z` that is closed at `t` (sent at
`t` or visited at `t+1`) has a helper on its other parent `w ∉ Z` at `t`: the closure is the one cell `Visited t w`. -/
theorem closed_outside {H : Type} (p : Tapes H) (t : ℕ) (Z : Finset Site)
    (hZ : ∀ x ∈ Z, ¬ Visited p t x) {z c w : Site} (hz : z ∈ Z) {bz : Bool} (hzc : step z bz = c)
    (hc : Sent p t c ∨ Visited p (t + 1) c) (hw : w ∉ Z) {bw : Bool} (hwc : step w bw = c) :
    Visited p t w := by
  obtain ⟨h, b, hb⟩ := (closed_iff_parent p t c).mp hc
  have hnot : p.pos h t ∉ Z := fun hm => hZ _ hm ⟨h, rfl⟩
  have hbz : b ≠ bz := by
    intro e
    subst e
    exact hnot (by rw [step_cancel b (hb.trans hzc.symm)]; exact hz)
  have hwz : bw ≠ bz := by
    intro e
    subst e
    exact hw (by rw [step_cancel bw (hwc.trans hzc.symm)]; exact hz)
  have e : b = bw := by
    cases b <;> cases bw <;> cases bz <;> simp_all
  subst e
  exact ⟨h, step_cancel b (hb.trans hwc.symm)⟩

#print axioms visited_joined
#print axioms closed_iff_parent
#print axioms closed_outside
end Short2755.Primary.RootGame.Alias29.Contacts
