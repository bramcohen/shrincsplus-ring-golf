import SignLogA5BucketState2752

/-! Only reachable offers and advances need semantic continuations.
See SignLogA5BucketLoop2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done Resume)
open Alias29.U2752.LogHeads.Scan (scratch)
open TopSeek (field Write incWord)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def answered (x : Paid) (d : Height) (u i : MachineState) :=
  Done (rootTree d) (atOffer d u) i (x.h (query (atOffer d u)))

inductive Reach (x : Paid) (d : Height) (c : ℕ → ℕ) (q : Word)
    (l r : MachineState) (ys : List Word) : MachineState → MachineState → List Word → Prop where
  | start : Reach x d c q l r ys l r ys
  | next {s t u v i j : MachineState} {p : Word} {xs : List Word}
      (before : Reach x d c q l r ys s t (p::xs)) (st : BucketState d c s t (p::xs) q)
      (scan : RootScan x.h x.p d c s t u v (p::xs) q)
      (left : answered x d u i) (right : answered x d v j)
      (gl : Resume (rootTree d) (atOffer d u) i) (gr : Resume (rootTree d) (atOffer d v) j) :
      Reach x d c q l r ys (reload d i) (reload d j) xs

structure Moved (d : Height) (c : ℕ → ℕ) (u v i j : MachineState) : Prop where
  inv : PairedInventory d c i j
  pc : i.pc = d.seek
  pc' : j.pc = d.seek
  left : Write u i (incWord u)
  right : Write v j (incWord v)
  same : field j 24 = field i 24
  zero : field i 28 = 0
  zero' : field j 28 = 0

structure Continuations (P : MachineState → Prop) (x : Paid) (d : Height) (c : ℕ → ℕ) (q : Word)
    (a b l r : MachineState) (ys : List Word) (B : ℕ) : Prop where
  hit : ∀ {s t u v i j p xs}, Reach x d c q l r ys s t (p::xs) →
    BucketState d c s t (p::xs) q → RootScan x.h x.p d c s t u v (p::xs) q →
    Held a b (atOffer d u) (atOffer d v) → answered x d u i → answered x d v j →
    i.getReg .x10 = 1 → j.getReg .x10 = 1 →
    (OfferReads x (atOffer d u) ∧ OfferReads x (atOffer d v)) ∧ (Issue.Opening.Typed i → P i)
  empty : ∀ {s t u v i j}, Reach x d c q l r ys s t [] →
    BucketState d c s t [] q → RootScan x.h x.p d c s t u v [] q →
    Moved d c u v i j → Held a b i j →
    pairBudgetFor P x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)

variable {x : Paid} {d : Height} {c : ℕ → ℕ} {q : Word} {s t u v : MachineState}

theorem BucketState.emptyDry (st : BucketState d c s t [] q)
    (scan : RootScan x.h x.p d c s t u v [] q) :
    ∃ i j, OwnerWalk x.h x.p u v i j 4 ∧ Dry x.h u i 4 ∧ Moved d c u v i j := by
  have pc : u.pc = d.seek+204 := scan.pc.trans (if_pos rfl)
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  have node' : v.getReg .x4 = 0x101040 :=
    (scan.out.right.regs .x4 (by unfold scratch; decide)).trans st.right.caller.scan.root
  have same : v.getReg .x13 = u.getReg .x13 := by
    rw [scan.out.left.regs .x13 (by unfold scratch; decide),
      scan.out.right.regs .x13 (by unfold scratch; decide)]
    exact st.right.step.trans (st.step.trans st.left.step.symm)
  obtain ⟨i,j,walk,dry,inv,a,b,f,g,e,z,w⟩ :=
    emptyWalkDry x.h x.p scan.frames pc (scan.out.pc.trans pc) node node' same
  exact ⟨i,j,walk,dry,inv,a,b,f,g,e,z,w⟩

theorem BucketState.empty (st : BucketState d c s t [] q)
    (scan : RootScan x.h x.p d c s t u v [] q) :
    ∃ i j, OwnerWalk x.h x.p u v i j 4 ∧ Moved d c u v i j := by
  obtain ⟨i,j,walk,_,moved⟩ := st.emptyDry (x := x) scan
  exact ⟨i,j,walk,moved⟩

#print axioms BucketState.empty
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
