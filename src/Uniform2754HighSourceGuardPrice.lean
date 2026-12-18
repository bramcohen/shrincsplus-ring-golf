import Uniform2754HighSourceLast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (H : Box n)

def terminalUnit : ℚ := 1/2048

theorem afterCut (free : ∀ a, Exposed k 34 (H a)) (a : Fin n) (s : Site) :
    probability (fun y => H a y ∧ (Event.path k y).site 45=s) ≤ probability (H a) * terminalUnit :=
  (pointAfter (free a) (by decide : 34≤45) (by decide) s).trans_eq (by norm_num [terminalUnit])

theorem endSites (free : ∀ a, Exposed k 34 (H a)) (T : Finset (Fin n)) (s : Fin n → Site) :
    probability (fun b => history H b ∧ ∀ a ∈ T, (Event.path k (b a)).site 45=s a) ≤
      probability (history H) * terminalUnit^T.card := by
  let P := fun a y => (Event.path k y).site 45=s a
  have q := historyHit T T (Subset.refl _) H P (fun _ => terminalUnit)
    (fun a _ => afterCut k H free a (s a))
  rw [prod_const] at q
  refine le_trans ?_ q
  apply probMono
  intro b e
  refine ⟨e.1,?_⟩
  intro a m
  have add (Q : Fin n → Ticket → Prop) (q : Q a (b a)) : a ∈ liveSet T Q b :=
    mem_filter.mpr ⟨m,q⟩
  exact add P (e.2 a m)

def lastFactor (n : ℕ) := n * terminalUnit + n*n*terminalUnit^2

theorem lastCost (free : ∀ a, Exposed k 34 (H a)) (x : Ticket) (i : ℕ) :
    tailCost (suffix k n x i) H ≤ probability (history H) * lastFactor n := by
  let d := (Event.terminal k x).mid
  let T : Fin n ⊕ (Fin n × Fin n) → Finset (Fin n) :=
    Sum.elim (fun a => {a}) (fun p => {p.1,p.2})
  let s : Fin n ⊕ (Fin n × Fin n) → Fin n → Site :=
    Sum.elim (fun _ _ => d) (fun p a => alternate d (decide (a≠p.1)))
  let B := fun j (b : Bucket n) => history H b ∧
    ∀ a ∈ T j, (Event.path k (b a)).site 45=s j a
  let A : Finset (Fin n ⊕ (Fin n × Fin n)) :=
    univ.filter (Sum.elim (fun _ => True) (fun p => p.1≠p.2))
  let C := fun j => probability (history H) * terminalUnit^(T j).card
  unfold tailCost
  refine le_trans (bucketUnion _ A B C ?_ (fun j _ => endSites k H free (T j) (s j))) ?_
  · rintro b ⟨v,u⟩
    have p := lastPairOfGuard k x b u.2
    obtain ⟨a,l⟩ := p false
    obtain ⟨c,r⟩ := p true
    rcases eitherParent l with m|m
    · exact ⟨.inl a,by simp [A],v,by simpa [T,s,d]⟩
    rcases eitherParent r with w|w
    · exact ⟨.inl c,by simp [A],v,by simpa [T,s,d]⟩
    have ne : a≠c := by
      rintro rfl
      have t := congrArg Fin.val (m.symm.trans w)
      simp [alternate] at t
      omega
    refine ⟨.inr (a,c),by simp [A,ne],v,?_⟩
    intro j hj
    simp only [T,Sum.elim_inr,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · simpa [s,d] using m
    simpa [s,d,Ne.symm ne] using w
  let D : Fin n ⊕ (Fin n × Fin n) → ℚ :=
    Sum.elim (fun _ => probability (history H) * terminalUnit)
      (fun _ => probability (history H) * terminalUnit^2)
  have eq (j) (m : j∈A) : C j = D j := by
    rcases j with a|⟨a,b⟩
    · simp [C,D,T]
    have ne : a≠b := (mem_filter.mp m).2
    simp [C,D,T,ne]
  rw [sum_congr rfl eq]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_) ?_
  · intro j _ _
    have g := probNN (history H)
    rcases j with a|p <;> simp [terminalUnit] <;> positivity
  rw [Fintype.sum_sum_type]
  simp [lastFactor]
  linarith
#print axioms lastCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
