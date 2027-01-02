import SignLogHeapSearchDet2752

/-!
Two hashes that agree on the common queries of two searches give the same logical search
(`SignLogHeapBounded2752.md` §6, "At search ends use logical determinism").

* `tip_answer_congr`, `step_congr`: if `h₁` and `h₂` agree on every query issued by the step
  from `c` under both, the two steps issue the same queries and reach the same configuration.
  At a tip the first packet is common; its common answer makes the second packet common.
* `trail_add`: `trail c (a + b) = trail c a ++ trail (succ^[a] c) b`.
* `queries_mem`: for `m < n` the queries of step `m` lie in `trail c n`.
* `two_hash`: two searches from one configuration under `h₁`, `h₂`, each with its first stop
  (`n₁`, `n₂`), and with `h₁ q = h₂ q` for every `q` in both traces, have `n₁ = n₂`, the same
  trace and the same end configuration.

No physical state is compared. The hypotheses are jointly satisfiable: take `h₁ = h₂` and the
first stop of `search_det`.
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {h₁ h₂ : Hash}

theorem tip_answer_congr
    (common : ∀ q ∈ tipCallsH l I h₁ H, q ∈ tipCallsH l I h₂ H → h₁ q = h₂ q) :
    tipAnswerH l I h₁ H = tipAnswerH l I h₂ H ∧ tipCallsH l I h₁ H = tipCallsH l I h₂ H := by
  have e0 := common _ (List.mem_cons_self ..) (List.mem_cons_self ..)
  have calls : tipCallsH l I h₁ H = tipCallsH l I h₂ H := by
    unfold tipCallsH; rw [e0]
  refine ⟨?_,calls⟩
  cases l with
  | ht0 =>
    unfold tipAnswerH
    simp only [Signer.Scan.Attached.Route.LowerCall.Tip.reply]
    exact e0
  | ht1 =>
    have m2 : Signer.Scan.Attached.Route.LowerCall.Tip.query (tipHeaderH .ht1 I H) I.tree
        (h₂ (TopHash.packet (tipWordsH .ht1 I H))) ∈ tipCallsH .ht1 I h₂ H :=
      List.mem_cons_of_mem _ (List.mem_singleton_self _)
    have e1 := common _ (by rw [calls]; exact m2) m2
    unfold tipAnswerH
    simp only [Signer.Scan.Attached.Route.LowerCall.Tip.reply]
    rw [e0]; exact e1
  | ht2 =>
    have m2 : Signer.Scan.Attached.Route.LowerCall.Tip.query (tipHeaderH .ht2 I H) I.tree
        (h₂ (TopHash.packet (tipWordsH .ht2 I H))) ∈ tipCallsH .ht2 I h₂ H :=
      List.mem_cons_of_mem _ (List.mem_singleton_self _)
    have e1 := common _ (by rw [calls]; exact m2) m2
    unfold tipAnswerH
    simp only [Signer.Scan.Attached.Route.LowerCall.Tip.reply]
    rw [e0]; exact e1

theorem step_congr (c : Config)
    (common : ∀ q ∈ queries l I h₁ c, q ∈ queries l I h₂ c → h₁ q = h₂ q) :
    queries l I h₁ c = queries l I h₂ c ∧ succ l I h₁ c = succ l I h₂ c := by
  obtain ⟨H,ph,L⟩ := c
  cases ph with
  | seek => exact ⟨rfl,rfl⟩
  | row => exact ⟨rfl,rfl⟩
  | resume n => exact ⟨rfl,rfl⟩
  | stopped => exact ⟨rfl,rfl⟩
  | tip =>
    obtain ⟨a,q⟩ := tip_answer_congr (l := l) (I := I) (H := H) common
    refine ⟨q,?_⟩
    show (⟨H.tipped l (tipAnswerH l I h₁ H)
        (firstTwin H.top.recs ((tipAnswerH l I h₁ H).extractLsb' 0 64)
          (Signer.Scan.Attached.Route.LowerCall.Tip.high l (tipAnswerH l I h₁ H))),
        .resume H.top.recs.length,L.add (body (7 * H.top.recs.length))⟩ : Config) =
      ⟨H.tipped l (tipAnswerH l I h₂ H)
        (firstTwin H.top.recs ((tipAnswerH l I h₂ H).extractLsb' 0 64)
          (Signer.Scan.Attached.Route.LowerCall.Tip.high l (tipAnswerH l I h₂ H))),
        .resume H.top.recs.length,L.add (body (7 * H.top.recs.length))⟩
    rw [a]
  | matched li ri =>
    have e := common _ (List.mem_singleton_self _) (List.mem_singleton_self _)
    refine ⟨rfl,?_⟩
    show matchedNext l I h₁ H li ri L = matchedNext l I h₂ H li ri L
    unfold matchedNext
    rw [e]

theorem trail_add (h : Hash) (a b : ℕ) (c : Config) :
    trail l I h c (a + b) = trail l I h c a ++ trail l I h ((succ l I h)^[a] c) b := by
  induction a generalizing c with
  | zero => simp only [Nat.zero_add,trail,List.nil_append,Function.iterate_zero,id]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [trail]
    rw [ih (succ l I h c),Function.iterate_succ_apply,List.append_assoc]

theorem queries_mem (h : Hash) (c : Config) {m n : ℕ} (hm : m < n) {q : Query}
    (mq : q ∈ queries l I h ((succ l I h)^[m] c)) : q ∈ trail l I h c n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1,by omega⟩
  rw [trail_add]
  simp only [trail]
  exact List.mem_append_right _ (List.mem_append_left _ mq)

theorem two_hash (c : Config) {n₁ n₂ : ℕ}
    (stop₁ : ((succ l I h₁)^[n₁] c).phase = .stopped)
    (min₁ : ∀ m < n₁, ((succ l I h₁)^[m] c).phase ≠ .stopped)
    (stop₂ : ((succ l I h₂)^[n₂] c).phase = .stopped)
    (min₂ : ∀ m < n₂, ((succ l I h₂)^[m] c).phase ≠ .stopped)
    (common : ∀ q ∈ trail l I h₁ c n₁, q ∈ trail l I h₂ c n₂ → h₁ q = h₂ q) :
    n₁ = n₂ ∧ trail l I h₁ c n₁ = trail l I h₂ c n₂ ∧
      (succ l I h₁)^[n₁] c = (succ l I h₂)^[n₂] c := by
  have up : ∀ m, m ≤ n₁ → m ≤ n₂ →
      (succ l I h₁)^[m] c = (succ l I h₂)^[m] c ∧ trail l I h₁ c m = trail l I h₂ c m := by
    intro m
    induction m with
    | zero => intro _ _; exact ⟨rfl,rfl⟩
    | succ m ih =>
      intro a b
      obtain ⟨ec,et⟩ := ih (by omega) (by omega)
      have sc := step_congr (l := l) (I := I) (h₁ := h₁) (h₂ := h₂) ((succ l I h₁)^[m] c)
        (fun q m1 m2 => common q (queries_mem h₁ c (by omega) m1)
          (queries_mem h₂ c (m := m) b (by rw [ec] at m2; exact m2)))
      refine ⟨?_,?_⟩
      · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',sc.2,ec]
      · rw [trail_add h₁ m 1,trail_add h₂ m 1,et]
        simp only [trail,List.append_nil]
        rw [sc.1,ec]
  have eq : n₁ = n₂ := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have := (up n₁ le_rfl lt.le).1
      exact min₂ n₁ lt (by rw [← this]; exact stop₁)
    · have := (up n₂ lt.le le_rfl).1
      exact min₁ n₂ lt (by rw [this]; exact stop₂)
  subst eq
  obtain ⟨a,b⟩ := up n₁ le_rfl le_rfl
  exact ⟨rfl,b,a⟩

#print axioms two_hash
end Alias29.U2752.LogHeap.Logical.Traverse
