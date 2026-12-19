import Uniform2754HighSourceOrderedEventCompanion44
import Uniform2754HighSourceOrderedEventBoundary
/-!
Bit independence of the last two turns and the last rank (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`turnsEq : Fin 4 x Fin 255 ~ Bool x Bool x Fin 255`, `(hi, r) |-> (hi % 2 = 1, hi / 2 % 2 = 1, r)`.
`routeSplit : Fin (2^46) ~ Fin 4 x Fin (2^44)` (top two bits, low 44 bits).
`turns_indep` : if `Hi` reads only the first route coordinate, the low 44 bits of the second and the `Vector11` part of the ranks, then
`P(Hi and (turn 44, turn 45, last rank) = tau) = P(Hi) / 1020`, which is the hypothesis `hind` of `comp_law`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

def turnsEq : Fin 4 × Fin 255 ≃ Bool × Bool × Fin 255 where
  toFun p := (decide (p.1.val % 2 = 1), decide (p.1.val / 2 % 2 = 1), p.2)
  invFun t := (⟨t.1.toNat + 2 * t.2.1.toNat, by
      rcases t with ⟨a, b, _⟩; cases a <;> cases b <;> simp⟩, t.2.2)
  left_inv := by
    rintro ⟨a, r⟩
    fin_cases a <;> simp
  right_inv := by
    rintro ⟨a, b, r⟩
    cases a <;> cases b <;> simp

def routeSplit : Fin (2 ^ 46) ≃ Fin 4 × Fin (2 ^ 44) :=
  (finCongr (by norm_num : 2 ^ 46 = 4 * 2 ^ 44)).trans finProdFinEquiv.symm

theorem routeSplit_hi (v : Fin (2 ^ 46)) : ((routeSplit v).1 : ℕ) = v.val / 2 ^ 44 := by
  simp [routeSplit, finProdFinEquiv]

theorem routeSplit_lo (v : Fin (2 ^ 46)) : ((routeSplit v).2 : ℕ) = v.val % 2 ^ 44 := by
  simp [routeSplit, finProdFinEquiv]

/-- The coordinates: the part `Hi` may read, and the part the turns read. -/
def tcoords : Ticket ≃ ((Fin 64 × Fin (2 ^ 44)) × Paths.Vector11) × (Fin 4 × Fin 255) where
  toFun y := (((y.1.1, (routeSplit y.1.2).2), (Paths.splitRanks y.2).1),
    ((routeSplit y.1.2).1, (Paths.splitRanks y.2).2))
  invFun z := ((z.1.1.1, routeSplit.symm (z.2.1, z.1.1.2)), Paths.splitRanks.symm (z.1.2, z.2.2))
  left_inv y := by
    rcases y with ⟨⟨a, v⟩, r⟩
    simp
  right_inv z := by
    rcases z with ⟨⟨⟨a, lo⟩, vec⟩, ⟨hi, r⟩⟩
    simp

theorem prob_snd_eq {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty α] (b0 : β) :
    probability (fun z : α × β => z.2 = b0) = 1 / (Fintype.card β : ℚ) := by
  rw [prob_eq_sum, Fintype.sum_prod_type]
  have hα : (Fintype.card α : ℚ) ≠ 0 := by
    have := Fintype.card_pos (α := α)
    positivity
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, nsmul_eq_mul, mul_one, Nat.cast_mul]
  field_simp

theorem turns_eq (y : Ticket) :
    (Event.turn y 44, Event.turn y 45, (Paths.splitRanks y.2).2) = turnsEq (tcoords y).2 := by
  have h45 : y.1.2.val / 2 ^ 45 = y.1.2.val / 2 ^ 44 / 2 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  simp only [tcoords, turnsEq, Equiv.coe_fn_mk, Event.turn, routeSplit_hi, h45]

/-- **Bit independence.**  `Hi` reads the first route coordinate, the low 44 bits of the second, and the `Vector11` part of the ranks. -/
theorem turns_indep (Hi : Ticket → Prop)
    (hHi : ∀ y y' : Ticket, y.1.1 = y'.1.1 → (routeSplit y.1.2).2 = (routeSplit y'.1.2).2 →
      (Paths.splitRanks y.2).1 = (Paths.splitRanks y'.2).1 → (Hi y ↔ Hi y'))
    (τ : Bool × Bool × Fin 255) :
    probability (fun y => Hi y ∧ (Event.turn y 44, Event.turn y 45, (Paths.splitRanks y.2).2) = τ) =
      probability Hi / 1020 := by
  have y0 : Ticket := ((⟨0, by norm_num⟩, ⟨0, by norm_num⟩), ⟨0, by norm_num⟩)
  have hQ : ∀ y : Ticket, ((Event.turn y 44, Event.turn y 45, (Paths.splitRanks y.2).2) = τ) ↔
      (tcoords y).2 = turnsEq.symm τ := by
    intro y
    rw [turns_eq, Equiv.eq_symm_apply]
  have h := prob_coords_equiv tcoords y0 Hi
    (fun y => (Event.turn y 44, Event.turn y 45, (Paths.splitRanks y.2).2) = τ)
    (fun y y' h => by
      simp only [tcoords, Equiv.coe_fn_mk, Prod.mk.injEq] at h
      exact hHi y y' h.1.1 h.1.2 h.2)
    (fun y y' h => by rw [hQ, hQ, h])
  rw [h]
  have hq : probability (fun y : Ticket =>
      (Event.turn y 44, Event.turn y 45, (Paths.splitRanks y.2).2) = τ) = 1 / 1020 := by
    rw [prob_congr hQ, prob_equiv tcoords]
    have e : (fun z => (tcoords (tcoords.symm z)).2 = turnsEq.symm τ) =
        fun z : ((Fin 64 × Fin (2 ^ 44)) × Paths.Vector11) × (Fin 4 × Fin 255) =>
          z.2 = turnsEq.symm τ := by
      funext z; simp
    haveI : Nonempty ((Fin 64 × Fin (2 ^ 44)) × Paths.Vector11) := ⟨(tcoords y0).1⟩
    rw [e, prob_snd_eq]
    simp [Fintype.card_prod]
  rw [hq]
  ring

#print axioms turns_indep
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
