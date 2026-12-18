import Alias29TreeLeafStep
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
open Alias29.Images.Tree (htN below_sp coefBufA coefBufB)
open Alias29.Images.Tree (shl_ofNat)
theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

/-- First query of a computation and what follows it. -/
def headQ {β : Type} : OracleComp HashSpec β → Option (Query × (BitVec 256 → OracleComp HashSpec β))
  | .pure _ => none
  | .liftBind q c => some (q, c)

theorem headQ_query {β : Type} (q : Query) (g : BitVec 256 → OracleComp HashSpec β) :
    headQ ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) = some (q, g) := rfl

theorem execSim_query_inv {β : Type} {R : Execution → β → Nat → Nat → Prop} {E : OracleComp HashSpec Execution} {q : Query}
    {g : BitVec 256 → OracleComp HashSpec β} (h : ExecSim R E ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g)) :
    ∃ f, E = ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) ∧
      ∀ a, ExecSim (fun e b blks calls => R e b (q.blocks + blks) (1 + calls)) (f a) (g a) := by
  generalize hp : ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) = p at h
  cases h with
  | pure h => exact by have := congrArg headQ hp; rw [headQ_query] at this; exact absurd this (by intro h; cases h)
  | @query_bind _ q' f g' h' =>
    have e := congrArg headQ hp
    rw [headQ_query, headQ_query, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨f, rfl, h'⟩

theorem query_bind_inj {β : Type} {q : Query} {f g : BitVec 256 → OracleComp HashSpec β}
    (h : ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) = ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g)) : f = g :=
  by have e := congrArg headQ h; rw [headQ_query, headQ_query, Option.some.injEq, Prod.mk.injEq] at e; exact e.2

theorem execSim_ghost {α γ β : Type} (g0 : γ) (cont : α × γ → OracleComp HashSpec β) (y : OracleComp HashSpec (α × γ)) :
    ∀ (R : Execution → β → Nat → Nat → Prop) (E : OracleComp HashSpec Execution),
      (∀ g, ExecSim R E ((Prod.fst <$> y) >>= fun a => cont (a, g))) → ExecSim R E (y >>= cont) := by
  induction y using OracleComp.inductionOn with
  | pure x => intro R E h; simpa using h x.2
  | query_bind q k ih =>
    intro R E h
    have h' : ∀ g, ExecSim R E ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun v => (Prod.fst <$> k v) >>= fun a => cont (a, g)) := fun g => by
      have := h g; rwa [map_bind, bind_assoc] at this
    obtain ⟨f, hE, _⟩ := execSim_query_inv (h' g0)
    subst hE
    rw [bind_assoc]
    refine ExecSim.query_bind fun a => ih a _ _ fun g => ?_
    obtain ⟨f', hE, h2⟩ := execSim_query_inv (h' g)
    have : f = f' := query_bind_inj hE
    subst this
    exact h2 a

/-- The machine computes the first part of a result; the second part may be anything that the ideal computation knows. -/
theorem simRun_ghost {image : Image} {s : MachineState} {α γ : Type} (g0 : γ) {y : OracleComp HashSpec (α × γ)} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} (h : SimRun image s (Prod.fst <$> y) m P) : SimRun image s y m (fun t x c => P t x.1 c) := by
  classical
  have ex : ∀ a, Out (Prod.fst <$> y) a → ∃ g, Out y (a, g) := fun a ha => ha (fun a => ∃ g, Out y (a, g)) <| by
    rw [map_eq_bind_pure_comp]; exact (Out.all y).bind fun x hx => (show ∃ g, Out y (x.1, g) from ⟨x.2, hx⟩)
  obtain ⟨f, hf1, hf2⟩ : ∃ f : α → γ → γ, (∀ a g, Out (Prod.fst <$> y) a → Out y (a, f a g)) ∧ ∀ a g, Out y (a, g) → f a g = g :=
    ⟨fun a g => if Out y (a, g) then g else if h : ∃ g, Out y (a, g) then h.choose else g, fun a g ha => by
      dsimp only; split_ifs with h1 h2
      · exact h1
      · exact h2.choose_spec
      · exact absurd (ex a ha) h2, fun a g h => if_pos h⟩
  intro fuel hf _ cont R hc
  rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
  exact execSim_ghost g0 (fun b => cont (b.1, f b.1 b.2)) y R _ fun g =>
    h fuel hf (fun a => cont (a, f a g)) R fun t a c hp hs => hc t (a, f a g) c ⟨hp.1, hf1 a g hp.2⟩ hs

/-! ### Costs and loops -/

theorem cost_add {a b : ExecCost} {K K' B B' : Nat} (h : Cost a K B) (h' : Cost b K' B') : Cost (a.add b) (K + K') (B + B') := by
  unfold Cost ExecCost.add at *; constructor <;> simp only [Nat.mul_add] <;> omega

theorem cost_mono {a : ExecCost} {K K' B B' : Nat} (h : Cost a K B) (hK : K ≤ K') (hB : B ≤ B') : Cost a K' B' :=
  ⟨h.1.trans (by omega), h.2.1.trans hB, h.2.2⟩

theorem cost_steps (k cyc : Nat) : Cost ⟨k, cyc, 0, 0⟩ cyc 0 := ⟨by simp, le_rfl, rfl⟩

/-- A loop whose body runs `f i` and keeps the invariant `I`, where `I i xs` holds before round `i`. -/
theorem seqM_run {image : Image} {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n m K B : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s → SimRun image s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B)) :
    ∀ k i xs s, i + k = n → I i xs s → SimRun image s (seqM f k i) (k * m) (fun t as c => I n (xs ++ as) t ∧ Cost c (k * K) (k * B)) := by
  intro k
  induction k with
  | zero =>
    intro i xs s hi hI
    refine (SimRun.of_steps_val [] (Steps.refl s)).conseq (by omega) ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    obtain rfl : i = n := by omega
    exact ⟨by simpa using hI, by simp [Cost]⟩
  | succ k ih =>
    intro i xs s hi hI
    rw [seqM]
    refine (SimRun.bind_flat (m₂ := k * m) (hstep i xs s (by omega) hI) (fun t a c ⟨h1, h2⟩ _ => ?_)).conseq (by rw [Nat.succ_mul]; omega) (fun _ _ _ h _ => h)
    have h3 := (ih (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
    rw [map_eq_bind_pure_comp] at h3
    refine h3.conseq le_rfl ?_
    rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
    refine ⟨by simpa using h4, cost_mono (cost_add h2 h5) ?_ ?_⟩ <;> rw [Nat.succ_mul] <;> omega

/-- Straight-line steps, then a run. -/
theorem steps_run {image : Image} {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t)
    (hr : SimRun image t ideal m (fun u a c => Q u a ((ExecCost.mk k cyc 0 0).add c))) (hm : k + m ≤ m') : SimRun image s ideal m' Q :=
  (SimRun.steps_then hs hr).conseq hm (by rintro _ _ _ ⟨_, h, _, rfl⟩ _; exact h)
/-- `seqM_run` with other costs for the first round. -/
theorem seqM_run_first {image : Image} {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n m K B m0 K0 : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s → SimRun image s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B)) (k i : Nat) (xs : List α) (s : MachineState) (hi : i + (k + 1) = n)
    (h0 : SimRun image s (f i) m0 (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K0 B)) :
    SimRun image s (seqM f (k + 1) i) (m0 + k * m) (fun t as c => I n (xs ++ as) t ∧ Cost c (K0 + k * K) ((k + 1) * B)) := by
  rw [seqM]
  refine SimRun.bind_flat (m₂ := k * m) h0 (fun t a c ⟨h1, h2⟩ _ => ?_)
  have h3 := (seqM_run hstep k (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
  rw [map_eq_bind_pure_comp] at h3
  refine h3.conseq le_rfl ?_
  rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
  exact ⟨by simpa using h4, cost_mono (cost_add h2 h5) le_rfl (by rw [Nat.succ_mul]; omega)⟩

/-- `poly_at`: Horner from the last coefficient. -/
theorem polyAt_spec {image : Image} {b : Word} (hF : FieldAt image b) (s : MachineState) (hpc : s.pc = b + FIELD_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32) (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t k cyc, k ≤ 1420 ∧ cyc ≤ 2020 ∧ Steps image s k cyc t ∧ NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t callerClob [stk s 32] := by
  exact polyAt_run hF.mulmod hF.poly_at rfl s hpc x a cs hx ha hcs hsp ha0 ha1
def startOf (coefs : List Nat) (lf ch : Nat) : Node := BitVec.ofNat 129 (polyAt (L_MAX * (lf % 12) + ch + 1) coefs)

#print axioms simRun_ghost

end Alias29.Images.FieldTree
