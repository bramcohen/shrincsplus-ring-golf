import Uniform2754TransportBottomDriverTarget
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

section
variable {sz : Sizes} {K A : Type}
open Finset
open Uniform2754.Menu (label mass fiber Answer)
variable (w : Layout K) (a : K → Accepted) (u : Setup K A) (T : Table)
    (draw : Output K → Label → Extra) (q : Query) (r : K × Coord → Bool)
def protectedHit (z : Answer) : Prop := w.target a (addr q) = some (label z)

theorem raw_bound :
    (((univ : Finset Answer).filter (protectedHit w a q)).card : ℚ) / (2^256:ℚ) ≤ Menu.m := by
  cases e : w.target a (addr q) with
  | none =>
    have empty : univ.filter (protectedHit w a q) = ∅ := by
      ext i
      simp [protectedHit,e]
    rw [empty,card_empty,Nat.cast_zero,zero_div]
    exact Menu.exact_limits.1
  | some v =>
    have exactFiber : univ.filter (protectedHit w a q) = fiber v := by
      ext i
      simp [protectedHit,e,fiber,eq_comm]
    rw [exactFiber]
    exact Menu.mass_le v

theorem recognized_saved (ret : Retained w a u T draw) (hr : Forward r)
    (ht : w.FromTable a u T) (o : Output K)
    (h : w.Recognized a u r (PublicRun.visible (original (w.build a u)) r) (addr q) o) :
    label (stored a draw (PublicRun.visible (original (w.build a u)) r) o).toFin = saved a o := by
  have cl : ∀ j, chosen a j = o → r j = true := by
    intro j hj
    subst o
    exact hr j (w.clear_inputs a u r j h.2.1 h.2.2.1)
  have eq := w.saved_answer a u T ht h.1
  rw [stored,supplied_eq w a u r o cl,ret o h.1 h.2.1,←eq,answer,fill_eq]

theorem output_step (ret : Retained w a u T draw) (hr : Forward r)
    (ht : w.FromTable a u T) (z : Answer)
    (hit : let v := PublicRun.visible (original (w.build a u)) r
           protectedHit w a q (resolver w a u draw v q (BitVec.ofFin z)).toFin) :
    protectedHit w a q z ∨
      ∃ o : Output K, pin a o = o ∧
        w.Recognized a u r (PublicRun.visible (original (w.build a u)) r) (addr q) o := by
  dsimp only [resolver] at hit
  rw [available_eq] at hit
  split at hit
  · rename_i e
    right
    refine ⟨e.choose,?_,e.choose_spec⟩
    have h := (w.recognized_iff a u r _ _ _).mp e.choose_spec
    have key : w.addresses (addr q) e.choose :=
      ⟨_,_,w.read e.choose,h.2.2.2.symm,rfl⟩
    rw [protectedHit,w.target_eq a _ e.choose key,
      recognized_saved w a u T draw q r ret hr ht e.choose e.choose_spec] at hit
    exact (pin_alias a e.choose h.1 (Option.some.inj hit).symm).symm
  exact Or.inl hit
end

section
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
end

variable {sz : Sizes} {K A : Type}
variable (w : Layout K) (a : K → Accepted) (u : Setup K A) (T : Table)
    (draw : Output K → Label → Extra) (p : Service sz (K × Coord)) (t : Raw sz Bool)
    (q : Query) (v : BitVec 256)

def Marked (s : Session sz × (K × Coord → Bool)) : Prop :=
  let x := original (w.build a u)
  match s.1.1 with
  | .ask j _ => cached j s.1.2 = none ∧
      protectedHit w a j (p.answer s.1.2 j (PublicRun.visible x s.2)).toFin
  | _ => False

theorem origin (ret : Retained w a u T draw) (ht : w.FromTable a u T) (n : ℕ)
    (h : Event.read q v ∈ (((install w a u draw p).machine t).run (original (w.build a u)) n).1.2)
    (hit : protectedHit w a q v.toFin) :
    let x := original (w.build a u)
    let run := (install w a u draw p).machine t
    ∃ i : Fin n, Marked w a u p (run.run x i.val) ∨
      ∃ o : Output K, pin a o = o ∧
        w.Recognized a u (run.run x i.val).2
          (PublicRun.visible x (run.run x i.val).2) (addr q) o := by
  intro x run
  obtain ⟨i,hi,k,es,r,he,fresh,ans⟩ := first_answer (install w a u draw p) t x q v n h
  refine ⟨⟨i,hi⟩,?_⟩
  change run.run x i = ((.ask q k,es),r) at he
  have hr : Forward r := by
    have same : (run.run x i).2 = publicSet p.grant (run.run x i).1.2 :=
      released w a u draw p t x i
    rw [he] at same
    exact (show r = publicSet p.grant es from same).symm ▸ public_forward p.grant es
  change Marked w a u p (run.run x i) ∨ ∃ o, pin a o = o ∧
    w.Recognized a u (run.run x i).2 (PublicRun.visible x (run.run x i).2) (addr q) o
  rw [he]
  rw [←ans] at hit
  rcases output_step w a u T draw q r ret hr ht
      (p.answer es q (PublicRun.visible x r)).toFin hit with h|h
  · exact Or.inl ⟨fresh,h⟩
  exact Or.inr h
end
end Uniform2754.Compiler
