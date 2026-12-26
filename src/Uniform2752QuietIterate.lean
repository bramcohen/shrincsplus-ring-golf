import Uniform2752QuietDoubling

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): second step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"a cyclic interval of length L transported m times covers L·2^m consecutive residues; each entry is hit between
the floor and ceiling of L·2^m/2049 times").
Statement first. `U c p` is one propagation step on a residue count vector `p : ℕ → ℕ` (each residue `r`
collects the counts of its two parents `1025 (r + c)` and `1025 (r + c + 2048)` mod 2049); `Ui cs` applies the steps
of a list of bits `cs` in order. `U_cnt`: for `c ≤ 1`, `1 ≤ b`, `U c` of the residue counts of `[b, b + L)`
agrees (at residues `< 2049`, `Agree`) with the residue counts of `[2b - c, 2b - c + 2L)`. `Ui_cnt_bounds`: for a list `cs` of bits (each `≤ 1`),
`1 ≤ b` and `r < 2049`, `L * 2 ^ cs.length / 2049 ≤ Ui cs (cnt b L) r ≤ ceiling (L * 2 ^ cs.length)`.
The hypotheses are jointly satisfiable (any list of bits, `b ≥ 1`, any `L`, `r < 2049`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Residue counts of the integer interval `[b, b + L)`. -/
def cnt (b L : ℕ) : ℕ → ℕ := fun r => (band b L r).card

/-- One propagation step: residue `r` collects its two parents. -/
def U (c : ℕ) (p : ℕ → ℕ) : ℕ → ℕ :=
  fun r => p ((1025 * (r + c)) % 2049) + p ((1025 * (r + c + 2048)) % 2049)

/-- The propagation steps of a list of bits, in order. -/
def Ui : List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [], p => p
  | c :: cs, p => Ui cs (U c p)

/-- Agreement on the residues `r < 2049`, the only ones a count vector is read at. -/
def Agree (p q : ℕ → ℕ) : Prop := ∀ r, r < 2049 → p r = q r

theorem Agree.trans {p q s : ℕ → ℕ} (h : Agree p q) (h' : Agree q s) : Agree p s :=
  fun r hr => (h r hr).trans (h' r hr)

theorem U_agree (c : ℕ) {p q : ℕ → ℕ} (h : Agree p q) : Agree (U c p) (U c q) := by
  intro r _
  simp only [U]
  rw [h _ (Nat.mod_lt _ (by decide)), h _ (Nat.mod_lt _ (by decide))]

theorem Ui_agree (cs : List ℕ) : ∀ {p q : ℕ → ℕ}, Agree p q → Agree (Ui cs p) (Ui cs q) := by
  induction cs with
  | nil => intro p q h; exact h
  | cons c cs ih => intro p q h; exact ih (U_agree c h)

theorem U_cnt (c b L : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) :
    Agree (U c (cnt b L)) (cnt (2 * b - c) (2 * L)) := by
  intro r hr
  exact (doubleBand c b L r hc hb hr).symm

theorem Ui_cnt (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) :
    ∀ (b L : ℕ), 1 ≤ b →
      ∃ b', 1 ≤ b' ∧ Agree (Ui cs (cnt b L)) (cnt b' (2 ^ cs.length * L)) := by
  induction cs with
  | nil =>
    intro b L hb
    exact ⟨b, hb, fun r _ => by simp [Ui]⟩
  | cons c cs ih =>
    intro b L hb
    have hc : c ≤ 1 := hcs c (List.mem_cons_self ..)
    obtain ⟨b', hb', e⟩ := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) (2 * b - c) (2 * L)
      (by omega)
    refine ⟨b', hb', ?_⟩
    have hlen : 2 ^ (c :: cs).length * L = 2 ^ cs.length * (2 * L) := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]
    rw [hlen]
    exact (Ui_agree cs (U_cnt c b L hc hb)).trans e

theorem Ui_cnt_bounds (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L r : ℕ) (hb : 1 ≤ b)
    (hr : r < 2049) :
    (2 ^ cs.length * L) / 2049 ≤ Ui cs (cnt b L) r ∧
      Ui cs (cnt b L) r ≤ ceiling (2 ^ cs.length * L) := by
  obtain ⟨b', _, e⟩ := Ui_cnt cs hcs b L hb
  rw [e r hr]
  exact ⟨bandMin b' _ r hr, bandMax b' _ r⟩

#print axioms U_agree
#print axioms U_cnt
#print axioms Ui_cnt
#print axioms Ui_cnt_bounds
end Short2755.Primary.RootGame.Alias29.Reentry
