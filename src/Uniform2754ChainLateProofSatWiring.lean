import Uniform2754ChainLateProofSatAcross

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch Sparse
noncomputable section
set_option maxHeartbeats 1800000

def Table.mass (t : Table) (k d : ℕ) :=
  Blend.rowSum (fun e => Blend.rowSum (t.rates d e) (4*(k+d+1))) (d+1)

theorem Table.mass_eq (t : Table) (k d : ℕ) :
    t.mass k d = ∑ e : Fin (d+1), ∑ q : Fin (4*(k+d+1)), t.rates d e.val q.val := by
  simp only [mass,sumRow]
  rw [←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun e _ => (Fin.sum_univ_eq_sum_range _ _).symm

def Jobs.Wired (J : Jobs) (R : Channels) (i : Bool) (k d : ℕ) :=
  let t := J.tables i k
  J.bank.Matches t k d (J.address i k d) ∧
    2^288 * t.mass k d < 2^t.bits ∧
    ∀ e ≤ d, ∀ q < 4*(k+d+1), R.row k i d e q = t.rates d e q

instance (J : Jobs) (R : Channels) (i : Bool) (k d : ℕ) : Decidable (J.Wired R i k d) := by
  unfold Jobs.Wired
  infer_instance

def LaneUsed (b n : ℕ) (i : Bool) (k d : ℕ) :=
  k+d ≤ n ∧ (if b = 0 then i = false ∧ d = 0 else k+d ≤ 10)

instance (b n : ℕ) (i : Bool) (k d : ℕ) : Decidable (LaneUsed b n i k d) := by
  unfold LaneUsed
  infer_instance

theorem Jobs.checkedAt {J : Jobs} {R : Channels} {S : Store} {A : Deck} {V : Page}
    {u b n g : ℕ} (h : J.Group S u b n g)
    (first : b = 0 → (J.common g).rep.i = false ∧ (J.plans g).top = 0)
    (valid : ∀ i k d, LaneUsed b n i k d → R.Valid A k d i)
    (wired : ∀ i k d, LaneUsed b n i k d → J.Wired R i k d)
    (small : V.Small) : J.Checks g A V := by
  let c := J.common g
  let p := J.plans g
  have hk := h.1.2.1
  have lo := h.1.2.2.1
  have used (d : ℕ) (hd : d ≤ p.top) : LaneUsed b n c.rep.i c.rep.w.k d := by
    unfold LaneUsed
    unfold p at hd
    unfold c
    unfold cut at lo
    split
    · rename_i hb
      exact ⟨by omega,(first hb).1,by have := (first hb).2;omega⟩
    · rename_i hb
      rw [if_neg hb] at lo
      constructor <;> omega
  have wire (d : ℕ) (hd : d ≤ p.top) := wired _ _ _ (used d hd)
  refine ⟨⟨?_,?_,?_⟩,fun d hd => (wire d hd).1⟩
  · intro d hd e he q hq
    exact (Channels.row_eq (valid _ _ _ (used d hd)) e he q).trans
      ((wire d hd).2.2 e he q hq)
  · intro d _ g' _ q _
    exact successorSmall small _ _ _ g' q
  intro d hd
  rw [←Table.mass_eq]
  exact (wire d hd).2.1

#print axioms Jobs.checkedAt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
