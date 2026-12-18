import Uniform2754TransportBottomDriverOutput
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000

variable {sz : Sizes} {K A : Type}

private theorem in_cache (q : Query) (v : BitVec 256) (es : History sz)
    (h : cached q es = some v) : Event.read q v ∈ es := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    rw [List.mem_cons]
    cases e with
    | issue => exact Or.inr (ih h)
    | read j a =>
      rw [cached] at h
      split at h
      · rename_i eq
        subst j
        rw [Option.some.inj h]
        exact Or.inl rfl
      exact Or.inr (ih h)

variable {D : Type} (p : Service sz D) (t : Raw sz Bool)
    (x : D → Label) (q : Query) (v : BitVec 256)

theorem first_answer (n : ℕ)
    (h : Event.read q v ∈ ((p.machine t).run x n).1.2) :
    ∃ i < n, ∃ k es r,
      (p.machine t).run x i = ((.ask q k,es),r) ∧
      cached q es = none ∧ p.answer es q (PublicRun.visible x r) = v := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases earlier : Event.read q v ∈ ((p.machine t).run x n).1.2
    · obtain ⟨i,hi,rest⟩ := ih earlier
      exact ⟨i,by omega,rest⟩
    rw [PublicRun.run] at h
    refine ⟨n,Nat.lt_succ_self n,?_⟩
    generalize (p.machine t).run x n = s at h earlier ⊢
    rcases s with ⟨⟨b,es⟩,r⟩
    cases b with
    | done => exact (earlier h).elim
    | sign =>
      simp [PublicRun.step,Service.machine,Service.next] at h
      exact (earlier h).elim
    | ask j k =>
      simp [PublicRun.step,Service.machine,Service.next,
        earlier] at h
      obtain ⟨rfl,hv⟩ := h
      cases e : cached q es with
      | none =>
        rw [e] at hv
        refine ⟨k,es,r,rfl,e,?_⟩
        have m : (p.machine t).merge ((.ask q k,es),r) = r := by
          funext j
          simp [PublicRun.merge,Service.machine,Service.offer]
        rw [←m]
        exact hv.symm
      | some z =>
        rw [e] at hv
        change v = z at hv
        subst v
        exact (earlier (in_cache q z es e)).elim

#print axioms first_answer
end
end Uniform2754.Compiler
