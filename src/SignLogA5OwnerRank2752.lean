import SignLogA5HeapMiss2752

/-! One rank for ordinary traversal and resumed owner offers.
See SignLogA5OwnerRank2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Stores.OwnerOffer (query count)
open Stores.OwnerOffer.Callback (Done Resume)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem pairBudgetFor.weaken {P : MachineState → MachineState → Prop} {h : Hash} {p : Place} {s t : MachineState} {L R M N : ℕ}
    (f : pairBudgetFor P h p s t L R) (l : L ≤ M) (r : R ≤ N) : pairBudgetFor P h p s t M N := by
  obtain ⟨u,v,i,j,left,right,alt⟩ := f
  refine ⟨u,v,i,j,left,right,?_⟩
  rcases alt with ⟨x,y,a,b⟩ | ⟨k,m,x,y,sp,fr,cf,kept,a,b⟩
  · exact .inl ⟨x,y,a.trans l,b.trans r⟩
  · exact .inr ⟨k,m,x,y,sp,fr,cf,kept,a.trans l,b.trans r⟩

abbrev OwnerInv := MachineState → MachineState → ℕ → Prop

inductive Phase (x : Paid) (a b : MachineState) (I : OwnerInv)
    (s t : MachineState) (n : ℕ) : Prop where
  | miss (l : MissSite x.caller s) (r : MissSite x.caller t) (room : 7 ≤ n)
  | move {u v : MachineState} {k m : ℕ} (walk : OwnerWalk x.h x.p s t u v k)
      (next : I u v m) (room : m+k ≤ n) (less : m < n)
  | offer {d : Stores.Owner.Height} {c : ℕ → ℕ} (roots : Roots d c s t)
      (l : Station x.caller s) (r : Station x.caller t) (more : count s ≠ 0)
      (room : 84845 ≤ n)
      (select : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
        i.getReg .x10 = 1 → j.getReg .x10 = 1 → OfferReads x s ∧ OfferReads x t)
      (again : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
        Resume x.caller s i → Resume x.caller t j → Held a b i j → j.pc = i.pc →
        j.getMem 0x2008 = i.getMem 0x2008 → slots i < slots s → I i j n)

variable {x : Paid} {a b d w u z : MachineState} {y : ℕ} {I : OwnerInv}

def Advances (x : Paid) (a b : MachineState) (I : OwnerInv) : Prop :=
  ∀ s t n, Held a b s t → I s t n → Phase x a b I s t n

theorem Front.ownerInduction (f : Front x d w y u z a b) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) (progress : Advances x a b I) (rank : ℕ) :
    ∀ s t n, n + slots s = rank → Held a b s t → I s t n →
      pairBudget x.h x.p s t (n + credit s) (n + credit t) := by
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro s t n eq held inv
    cases progress s t n held inv with
    | miss l r room => exact heapMiss x.h x.p l r (by omega) (by omega)
    | @move i j k m walk next room less =>
      have same : slots i = slots s := by unfold slots; rw [walk.left.quiet.number]
      have tail := ih (m + slots i) (by omega) i j m rfl (walk.held held) next
      exact (walk.prepend tail).weaken (by omega) (by omega)
    | offer roots l r more room select again =>
      apply f.offerPair launch init held roots l r more room room
        (fun i j di dj hi hj => ⟨select i j di dj hi hj,id⟩)
      intro i j left right go go' keep pc pos dec
      exact ih (n + slots i) (by omega) i j n rfl keep
        (again i j left right go go' keep pc pos dec)

def ownerAllowance : ℕ :=
  320*63620 + 40*1150000 + 2568*24500 + 11*23224848 + 500000 +
    450*13504 + 267*4480 + 63620 + 84845

theorem ownerAllowance_exact : ownerAllowance + 158869778 + 114772490 = 666311421 := by
  decide

theorem Front.ownerBudget {n : ℕ} (f : Front x d w y u z a b) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) (progress : Advances x a b I)
    (start : I a b n) (limit : n ≤ 507441643) :
    pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580) := by
  have path := f.ownerInduction launch init progress (n + slots a) a b n rfl f.held start
  rw [f.fresh.1.amount.2.2,f.fresh.2.amount.2.2] at path
  have large : 666311421 ≤ CYCLE_LIMIT - 33688580 := by decide
  exact path.weaken (by omega) (by omega)

#print axioms pairBudgetFor.weaken
#print axioms Front.ownerInduction
#print axioms ownerAllowance_exact
#print axioms Front.ownerBudget
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
