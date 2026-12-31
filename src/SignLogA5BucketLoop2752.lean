import SignLogA5BucketReach2752

/-! Charge attempts against the physical slot count through all partner rejections.
See SignLogA5BucketLoop2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Stores.Owner (Height)
open Stores.OwnerOffer (count)
open TopSeek (side)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {P : MachineState → MachineState → Prop} {x : Paid} {d : Height} {c : ℕ → ℕ} {q : Word}
  {a b l r e w z y : MachineState} {target B : ℕ} {ys : List Word}

theorem loop (f : Cross x e w target y z a b) (launch : Launch x e w)
    (init : nextBank .ht0 x.v) (tree : rootTree d = x.caller)
    (cont : Continuations P x d c q a b l r ys B) (room : 84845 ≤ B)
    (s t : MachineState) (xs : List Word) (reach : Reach x d c q l r ys s t xs)
    (held : Held a b s t) (st : BucketState d c s t xs q) :
    pairBudgetFor P x.h x.p s t (B+18+40*slots s+credit s) (B+18+40*slots s+credit t) := by
  induction xs generalizing s t with
  | nil =>
    obtain ⟨u,v,scan⟩ := rootScan x.h x.p st.inv st.left.caller.scan st.right.caller.scan
      st.first st.second st.live
    obtain ⟨i,j,step,moved⟩ := st.empty (x := x) scan
    have next := cont.empty reach st scan moved (step.held (scan.walk.held held))
    have same : slots i = slots s := by
      unfold slots
      rw [step.left.quiet.number,scan.walk.left.quiet.number]
    exact (scan.walk.prepend (step.prepend next)).weaken (by omega) (by omega)
  | cons p xs ih =>
    obtain ⟨u,v,scan⟩ := rootScan x.h x.p st.inv st.left.caller.scan st.right.caller.scan
      st.first st.second st.live
    have pass := st.right.row.paid.trans st.left.row.paid.symm
    have bit := st.right.bit.trans ((congrArg side st.step).trans st.left.bit.symm)
    obtain ⟨step,roots,left,right⟩ := scan.offer st.left.caller st.right.caller st.drawn
      pass bit st.source st.twins
    rw [tree] at left right
    have keep := step.held (scan.walk.held held)
    have num : count (atOffer d u) = count s :=
      step.left.quiet.number.trans scan.walk.left.quiet.number
    have more : count (atOffer d u) ≠ 0 := by rw [num]; exact st.more
    have eq : slots (atOffer d u) = slots s := congrArg BitVec.toNat num
    have pos : 0 < slots s := by
      by_contra bad
      apply st.more
      apply BitVec.eq_of_toNat_eq
      change slots s = 0
      omega
    let L := B+39+40*(slots s-1)
    have enough : 84845 ≤ L := by unfold L; omega
    have offer : pairBudgetFor P x.h x.p (atOffer d u) (atOffer d v)
        (L + credit (atOffer d u)) (L + credit (atOffer d v)) := by
      apply f.offerPair launch init keep roots left right more enough enough
      · intro i j dl dr hit hit'
        rw [← tree] at dl dr
        exact cont.hit reach st scan keep dl dr hit hit'
      · intro i j dl dr gl gr now _ _ dec
        rw [← tree] at dl dr gl gr
        obtain ⟨reloads,newState⟩ := st.next scan dl dr gl gr
        have path := ih (reload d i) (reload d j) (.next reach st scan dl dr gl gr)
          (reloads.held now) newState
        have same : slots (reload d i) = slots i := rfl
        exact (reloads.prepend path).weaken (by unfold L; omega) (by unfold L; omega)
    exact (scan.walk.prepend (step.prepend offer)).weaken (by unfold L; omega) (by unfold L; omega)

theorem bucketLoop (f : Cross x e w target y z a b) (launch : Launch x e w)
    (init : nextBank .ht0 x.v) (tree : rootTree d = x.caller)
    (cont : Continuations P x d c q a b l r ys B) (room : 84845 ≤ B)
    (held : Held a b l r) (st : BucketState d c l r ys q) :
    pairBudgetFor P x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) :=
  loop f launch init tree cont room l r ys .start held st

#print axioms loop
#print axioms bucketLoop
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
