import Alias29PortAll

/-! Charge a repeated endpoint only against earlier entries of the same child.
The two child lists may agree with one another without aborting the search. -/
namespace Uniform2754.Calls
open Finset ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000

abbrev Earlier (m : ℕ) := Σ i : Fin m, Fin i.val

theorem earlier_card (m : ℕ) : Fintype.card (Earlier m) = m * (m-1) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id]

variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] (π : V → N) (κ : ℝ) (hk : 0 ≤ κ)
    (atom : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V)

include hk atom in
omit [Fintype N] in
theorem repeat_prob {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (idx : Fin m ↪ I) :
    pr (fun h : I → V => ¬ (List.ofFn fun i => π (h (idx i))).Nodup) ≤
      ((m * (m-1) / 2 : ℕ) : ℝ) * κ := by
  let smaller (p : Earlier m) : Fin m := ⟨p.2.val, p.2.isLt.trans p.1.isLt⟩
  let coll (p : Earlier m) (h : I → V) := π (h (idx p.1)) = π (h (idx (smaller p)))
  have pair (p : Earlier m) : pr (coll p) ≤ κ := by
    have ne : idx (smaller p) ≠ idx p.1 :=
      idx.injective.ne (show smaller p < p.1 from p.2.isLt).ne
    have b := pr_coord_le π κ atom (idx p.1) (fun h => π (h (idx (smaller p))))
      (fun _ => True) (fun h v => by simp [Function.update_of_ne ne]) (fun _ _ => Iff.rfl)
    simp only [and_true] at b
    exact b.trans (mul_le_of_le_one_right hk (pr_le_one _))
  rw [← earlier_card,← card_univ]
  refine (pr_mono (Q := fun h => ∃ p ∈ (univ : Finset (Earlier m)), coll p h) ?_).trans
    (pr_exists univ coll κ fun p _ => pair p)
  intro h bad
  by_contra none
  apply bad
  apply List.nodup_ofFn.mpr
  intro i j eq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact False.elim (none ⟨⟨j, ⟨i.val,lt⟩⟩,mem_univ _,eq.symm⟩)
  · rfl
  · exact False.elim (none ⟨⟨i, ⟨j.val,gt⟩⟩,mem_univ _,eq⟩)

variable (res : ∀ b, N → Fin (2^b))

/-- Independent endpoints. No conditioning on distinctness in the shortage term. -/
def endpointBill (κ : ℝ) : Shp → ℝ
  | .tip _ => 0
  | .join b n l r => endpointBill κ l + endpointBill κ r +
    (pT (Fin (2^b)) l.cap l.cap n + 2 * (((l.cap * (l.cap-1) / 2 : ℕ) : ℝ) * κ))

include hk atom in
theorem endpoint_loss : ∀ s : Shp, s.WF → BalAt π res s →
    pr (fun o : Orc N V s => ¬ Goodn π res s o) ≤ endpointBill κ s
  | .tip _, _, _ => by
    rw [pr_congr (Q := fun _ => False) fun o => by simp [Goodn]]
    simp [pr,endpointBill]
  | .join b n l r, hw, hb => by
    obtain ⟨_, _, hc, hl, hr⟩ := hw
    have p0 : 0 ≤ pT (Fin (2 ^ b)) l.cap l.cap n := pr_nonneg _
    let ok (xs ys : List N) := xs.Nodup ∧ ys.Nodup ∧
      n ≤ (disc (eqr (res b)) xs ys (xs.length + ys.length)).length
    rw [endpointBill]
    refine pr_join b n l r _ _ (fun o => ok (vls π res l o.1) (vls π res r o.2))
      _ _ _ (endpoint_loss l hl hb.2.1) (endpoint_loss r hr hb.2.2)
      (by positivity) fun s h1 h2 => ?_
    have step := ex_vals π res b n l r hc s h1 h2
      (fun xs ys => if ¬ ok xs ys then (1 : ℝ) else 0)
    let I := Fin l.cap ⊕ Fin l.cap
    let xs (h : I → V) := List.ofFn fun i => π (h (Sum.inl i))
    let ys (h : I → V) := List.ofFn fun i => π (h (Sum.inr i))
    refine le_trans (le_of_eq ?_) (le_trans (le_of_eq step) ?_)
    · exact expect_congr rfl fun h _ => by congr
    refine le_trans (le_of_eq (b := pr fun h : I → V => ¬ ok (xs h) (ys h)) ?_) ?_
    · exact expect_congr rfl fun h _ => by congr
    refine (pr_mono (Q := fun h : I → V =>
      (disc (eqr (res b)) (xs h) (ys h) (l.cap + l.cap)).length < n ∨
        ¬ (xs h).Nodup ∨ ¬ (ys h).Nodup) ?_).trans ((pr_or _ _).trans (add_le_add ?_ ?_))
    · intro h bad
      by_contra no
      push Not at no
      exact bad ⟨no.2.1,no.2.2,by simpa [xs,ys] using no.1⟩
    · refine (pr_disc_le π (res b) hb.1 l.cap (l.cap + l.cap) n le_rfl).trans (le_of_eq ?_)
      rw [show (l.cap + l.cap + 1) / 2 = l.cap by omega,show (l.cap + l.cap) / 2 = l.cap by omega]
    · rw [two_mul]
      exact (pr_or _ _).trans (add_le_add
        (repeat_prob π κ hk atom (I:=I) (m:=l.cap) ⟨Sum.inl,Sum.inl_injective⟩)
        (repeat_prob π κ hk atom (I:=I) (m:=l.cap) ⟨Sum.inr,Sum.inr_injective⟩))

#print axioms endpoint_loss
end
end Uniform2754.Calls
