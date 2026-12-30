import SignLogHeapSearchDet2752

/-!
Common-request determinism of the lower search (ReaderRowsLog2752 Lemma 3.3, search part), on the
logical traversal: the configurations `succ l I h` depend on the hash only through its answers to
the requests the run makes.

* `step_common`: at one configuration, two hashes that agree on every request both make give
  the same request list and the same successor. At a tip the first request is the same for both;
  its answer fixes the second.
* `run_common`: the same for `n` steps, with agreement on the common requests of the two trails.
* `trail_add`: `trail c (m + k) = trail c m ++ trail (succ^[m] c) k`.
* `stop_common`: two runs from one configuration, each stopped first at `nᵢ`, with hashes that
  agree on the common requests of their two trails, have `n₁ = n₂`, the same trail and the same
  end configuration.
* `outcome_kind`: at an end state the case (root hit or miss) is fixed by the heap:
  `RootHit l I H t ↔ H.active = 1`.

So two lower searches from root seeks of one heap with one input record `I`, under hashes that
agree on their common requests, make the same requests, stop at the same step, end at the same
heap and end in the same case, whatever the rest of their machine states. No hypotheses beyond
the stated agreement.
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {h₁ h₂ : Hash}

theorem step_common (c : Config)
    (ag : ∀ q ∈ queries l I h₁ c, q ∈ queries l I h₂ c → h₁ q = h₂ q) :
    queries l I h₁ c = queries l I h₂ c ∧ succ l I h₁ c = succ l I h₂ c := by
  obtain ⟨H,ph,L⟩ := c
  cases ph with
  | tip =>
    have pk := ag (TopHash.packet (tipWordsH l I H)) List.mem_cons_self List.mem_cons_self
    have qe : queries l I h₁ ⟨H,.tip,L⟩ = queries l I h₂ ⟨H,.tip,L⟩ := by
      change TopHash.packet (tipWordsH l I H) ::
          extraH l (tipHeaderH l I H) I.tree (h₁ (TopHash.packet (tipWordsH l I H))) =
        TopHash.packet (tipWordsH l I H) ::
          extraH l (tipHeaderH l I H) I.tree (h₂ (TopHash.packet (tipWordsH l I H)))
      rw [pk]
    have ta : tipAnswerH l I h₁ H = tipAnswerH l I h₂ H := by
      unfold tipAnswerH
      cases l with
      | ht0 => exact pk
      | ht1 | ht2 =>
        have m3 : Signer.Scan.Attached.Route.LowerCall.Tip.query (tipHeaderH _ I H) I.tree
            (h₁ (TopHash.packet (tipWordsH _ I H))) ∈ queries _ I h₁ ⟨H,.tip,L⟩ :=
          List.mem_cons_of_mem _ List.mem_cons_self
        have m4 := qe ▸ m3
        change h₁ (Signer.Scan.Attached.Route.LowerCall.Tip.query (tipHeaderH _ I H) I.tree
            (h₁ (TopHash.packet (tipWordsH _ I H)))) =
          h₂ (Signer.Scan.Attached.Route.LowerCall.Tip.query (tipHeaderH _ I H) I.tree
            (h₂ (TopHash.packet (tipWordsH _ I H))))
        rw [← pk]
        exact ag _ m3 m4
    refine ⟨qe,?_⟩
    simp only [succ]
    rw [ta]
  | matched li ri =>
    have pk := ag (pairQuery l I H li ri) (List.mem_singleton_self _) (List.mem_singleton_self _)
    refine ⟨rfl,?_⟩
    show matchedNext l I h₁ H li ri L = matchedNext l I h₂ H li ri L
    unfold matchedNext
    rw [pk]
  | seek => exact ⟨rfl,rfl⟩
  | row => exact ⟨rfl,rfl⟩
  | resume n => exact ⟨rfl,rfl⟩
  | stopped => exact ⟨rfl,rfl⟩

theorem trail_succ (h : Hash) (c : Config) (n : ℕ) :
    trail l I h c (n + 1) = queries l I h c ++ trail l I h (succ l I h c) n := rfl

theorem run_common (c : Config) (n : ℕ)
    (ag : ∀ q ∈ trail l I h₁ c n, q ∈ trail l I h₂ c n → h₁ q = h₂ q) :
    trail l I h₁ c n = trail l I h₂ c n ∧ (succ l I h₁)^[n] c = (succ l I h₂)^[n] c := by
  induction n generalizing c with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have s := step_common c (fun q a b => ag q (by rw [trail_succ]; exact List.mem_append_left _ a)
      (by rw [trail_succ]; exact List.mem_append_left _ b))
    have ih' := ih (succ l I h₁ c) (by
      intro q a b
      refine ag q (by rw [trail_succ]; exact List.mem_append_right _ a) ?_
      rw [trail_succ,← s.2]
      exact List.mem_append_right _ b)
    refine ⟨?_,?_⟩
    · rw [trail_succ,trail_succ,s.1,ih'.1,s.2]
    · rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih'.2,s.2]

theorem trail_add (h : Hash) (c : Config) (m k : ℕ) :
    trail l I h c (m + k) = trail l I h c m ++ trail l I h ((succ l I h)^[m] c) k := by
  induction m generalizing c with
  | zero => simp [trail]
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 by omega,trail_succ,trail_succ,ih,List.append_assoc,
      Function.iterate_succ_apply]

theorem stop_common {c : Config} {n₁ n₂ : ℕ}
    (st₁ : ((succ l I h₁)^[n₁] c).phase = .stopped)
    (live₁ : ∀ m < n₁, ((succ l I h₁)^[m] c).phase ≠ .stopped)
    (st₂ : ((succ l I h₂)^[n₂] c).phase = .stopped)
    (live₂ : ∀ m < n₂, ((succ l I h₂)^[m] c).phase ≠ .stopped)
    (ag : ∀ q ∈ trail l I h₁ c n₁, q ∈ trail l I h₂ c n₂ → h₁ q = h₂ q) :
    n₁ = n₂ ∧ trail l I h₁ c n₁ = trail l I h₂ c n₂ ∧
      (succ l I h₁)^[n₁] c = (succ l I h₂)^[n₂] c := by
  have pre : ∀ m, m ≤ n₁ → m ≤ n₂ →
      trail l I h₁ c m = trail l I h₂ c m ∧ (succ l I h₁)^[m] c = (succ l I h₂)^[m] c := by
    intro m a b
    apply run_common c m
    intro q x y
    refine ag q ?_ ?_
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
      rw [trail_add]; exact List.mem_append_left _ x
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
      rw [trail_add]; exact List.mem_append_left _ y
  have eq : n₁ = n₂ := by
    rcases Nat.lt_trichotomy n₁ n₂ with lt | e | gt
    · have := (pre n₁ le_rfl lt.le).2
      exact absurd (this ▸ st₁) (live₂ n₁ lt)
    · exact e
    · have := (pre n₂ gt.le le_rfl).2
      exact absurd (this.symm ▸ st₂) (live₁ n₂ gt)
  subst eq
  obtain ⟨a,b⟩ := pre n₁ le_rfl le_rfl
  exact ⟨rfl,a,b⟩

theorem outcome_kind {H : Heap} {t : MachineState} (o : Outcome l I H t) :
    (RootHit l I H t ↔ H.active = 1) := by
  refine ⟨fun r => r.act,fun one => ?_⟩
  rcases o with ⟨_,_,na⟩ | r
  · exact absurd one na
  · exact r

end Alias29.U2752.LogHeap.Logical.Traverse
