import ReaderOwnerIssue2752
import SignLogOwnerModel2752
import SignLogCapOwnerHeap2752
import SignLogOwnerOutcome2752

/-! R3oOwner2752 §§4–5. First tree return before the writer. -/
noncomputable section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open ShrincsGolfCandidate.Match (pr)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel

theorem short_of_fits {Q V : Type} [Fintype Q] [DecidableEq Q]
    (M : RootModel Q V 0) {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (left : Fits M.left (ownerSide u)) (right : Fits M.right (ownerSide u)) :
    pr (fun z => ¬ (M.rootOf z).Good 0 ∨ ((M.rootOf z).Good 0 ∧ M.ovfOf z)) ≤
      (Uniform2753.CountScreen.Rates.loss 0 : ℝ) := by
  apply M.owner_short hu
  · change M.left.T + M.right.T ≤ _
    rw [left.slots,right.slots]
    exact side_slots hu
  · rw [← side_base hu]
    exact left.base M.eL
  · rw [← side_base hu]
    exact right.base M.eR

theorem model_short {Q : Type} [Fintype Q] [DecidableEq Q]
    {w : ℕ} (hw : w = 16 ∨ w = 32 ∨ w = 64) (e : Ports w ↪ Q) :
    pr (fun z => ¬ ((model w e).rootOf z).Good 0 ∨
      (((model w e).rootOf z).Good 0 ∧ (model w e).ovfOf z)) ≤
      (Uniform2753.CountScreen.Rates.loss 0 : ℝ) :=
  short_of_fits (model w e) hw ((ownerKit w).build (lhs e)).fits ((ownerKit w).build (rhs e)).fits

#print axioms short_of_fits
#print axioms model_short
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel

namespace Alias29.U2752.LogCap.OwnerPass
open SignerLog (image)
open SignerLog.Scan (RetryCut)
open SignerLog.Scan.TargetStages.Issue (Prefix observe ownerStop)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed log_layout tail_code owner_cut)
open Signer.Scan.OwnerPath (Height resume)

def Hit (h : Hash) (s : MachineState) (i : ℕ) : Prop :=
  ∃ (t : MachineState) (l : Height), Prefix image h ownerStop s t i ∧
    t.pc = resume l ∧ t.getReg .x10 = 1

def FirstOne (h : Hash) (s : MachineState) : Prop :=
  ∃ i, Hit h s i ∧ ∀ j, j < i →
    ¬ Hit h s j ∧ ∀ t k, Prefix image h ownerStop s t j → ¬ RetryCut t .owner k

theorem firstOne_of_typed {h : Hash} {s u : MachineState} {i : ℕ}
    (path : Prefix image h ownerStop s u i) (typed : Typed u)
    (room : i + 84845 ≤ CYCLE_LIMIT) : FirstOne h s := by
  obtain ⟨x,eq,_⟩ := Typed.end_at log_layout tail_code typed path room
  obtain ⟨l,_,_,_,_,_,back,_⟩ := typed
  have hit : Hit h s i := ⟨u,l,path,back.pc,back.ok⟩
  have someHit : ∃ n, Hit h s n := ⟨i,hit⟩
  have bound : Nat.find someHit ≤ i := Nat.find_min' someHit hit
  refine ⟨Nat.find someHit,Nat.find_spec someHit,?_⟩
  intro j hj
  refine ⟨Nat.find_min someHit hj,?_⟩
  intro t k earlier cut
  have le : k ≤ 54 := by
    have all : ∀ {stage n}, RetryCut t stage n → n ≤ 54 := by
      intro stage n endAt
      cases endAt <;> decide
    exact all cut
  obtain ⟨v,last,pc,_⟩ := owner_cut h cut rfl
  have fail := (earlier.trans last).finish (Or.inl (Or.inl pc))
    (show j + (k-45) ≤ CYCLE_LIMIT by omega)
  rw [fail] at eq
  change v = _ at eq
  have clash := pc.symm.trans (congrArg (fun z : MachineState => z.pc) eq)
  exact absurd clash (by change ¬ ((0x8ce8 : Word) = 0x74bc); decide)

theorem firstOne_of_prepared {ι : Type} {h : Hash} {s : MachineState}
    {c : Fin (newCT 0)} {f : ι → Ans} {xs : List ι}
    (ready : Prepared h c f xs s)
    (win : lost (strictHit c) (matchOffer c) f xs 14 = false) : FirstOne h s := by
  obtain ⟨l,I,u,n,b,order,init,pre,zero,size,room⟩ := ready
  have won : Wins c f xs u := by
    rw [Wins,zero,Nat.sub_zero]
    exact win
  obtain ⟨t,k,path,bound,typed⟩ := order.run init (by omega) size won
  exact firstOne_of_typed (pre.trans path) typed (by omega)

#print axioms firstOne_of_typed
#print axioms firstOne_of_prepared
end Alias29.U2752.LogCap.OwnerPass

namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.U2752.LogCap.OwnerPass (FirstOne Prepared firstOne_of_prepared)
open Uniform2752.Reuse.Mask (OwnerFacts OwnerRow DrawSplit upperHiLeaf)
open Uniform2752.Digest (Place)
variable {D : Finset Query} {L : Uniform2752.Reuse.Mask.Layout D}

structure Isolated (L : Uniform2752.Reuse.Mask.Layout D) where
  carry : Place → (D → Ans) → Fin (newCT 0)
  norm : Place → (D → Ans) → Hash
  start : Place → Fin (newCT 0) → MachineState
  high : ∀ p (x y : D → Ans), (∀ d ∈ upperHiLeaf L, x d = y d) → carry p x = carry p y
  fixed : ∀ p (x y : D → Ans), (∀ d ∈ L.leaf.F p, x d = y d) → norm p x = norm p y

def Isolated.row (A : Isolated L) : OwnerRow L where
  T := Place × Fin (newCT 0)
  N := Place × Hash
  t p x := (p,A.carry p x)
  nb p x := (p,A.norm p x)
  exitOne a b := a.1 = b.1 ∧ FirstOne b.2 (A.start a.1 a.2)
  t_hi p x y same := Prod.ext rfl (A.high p x y same)
  nb_F p x y same := Prod.ext rfl (A.fixed p x y same)

def Isolated.facts (A : Isolated L) (p : Place) (x : D → Ans)
    (sp : DrawSplit (L.leaf.J p)) {w : ℕ} (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (e : Ports w ↪ sp.N)
    (ready : ∀ v : L.leaf.J p → Ans,
      let z := (sp.equiv v).1
      let f := A.norm p ((L.leaf.place p).install x v)
      ((model w e).rootOf z).Good 0 → ¬ (model w e).ovfOf z →
      Prepared f (A.carry p x) (fun j => BitVec.ofFin ((sp.equiv v).2 j))
        (((model w e).rootOf z).order 0) (A.start p (A.carry p x))) :
    OwnerFacts A.row p x :=
  ownerOfOrders A.row p x sp (A.carry p x) (model w e).rootOf (model w e).ovfOf
    (model_short hw e) (fun v good ok won =>
      ⟨rfl,firstOne_of_prepared (ready v good ok) won⟩)

#print axioms Isolated.row
#print axioms Isolated.facts
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
