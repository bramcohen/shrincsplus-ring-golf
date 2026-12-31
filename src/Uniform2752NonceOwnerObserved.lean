import Uniform2752NonceOwnerOffer

/-! See ReaderOwnerObserved2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (observed owner)
open OwnerPath (top bit chosen sibling)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem observedList (K : Fin 4) (R j : ℕ) (le : j ≤ top (owner K)) (b : Bool) :
    ∃ w : List Bool, w.length = top (owner K)+1-j ∧
      ∀ s, ptr s w = edge (observed K R s j) b := by
  let d := top (owner K)
  suffices walk : ∀ n k : ℕ, k+n = d → ∀ c : Bool, ∃ w : List Bool,
      w.length = d+1-k ∧ ∀ s, ptr s w = edge (observed K R s k) c from
    walk (d-j) j (by unfold d; omega) b
  intro n
  induction n with
  | zero =>
    intro k e c
    have eq : k = top (owner K) := e
    refine ⟨[c],by simp only [List.length_singleton]; omega,?_⟩
    intro s
    rw [eq,PathWire.observed_top]
    rfl
  | succ n ih =>
    intro k e c
    have lt : k < top (owner K) := by unfold d at e; omega
    obtain ⟨w,len,prev⟩ := ih (k+1) (by omega) (if bit R (k+1) = 0 then false else true)
    refine ⟨w ++ [c],by rw [List.length_append,List.length_singleton]; omega,?_⟩
    intro s
    have step : ptr s w = chosen R (k+1) (observed K R s) := by
      rw [prev,chosen]
      split <;> rfl
    rw [ptr_append s (by omega),step,PathWire.observed_next lt]

theorem TreeEq.tip {K : Fin 4} {s t : MachineState}
    (e : TreeEq (top (owner K)) s t) (R : ℕ) :
    let p := chosen R 0 (observed K R s)
    let q := chosen R 0 (observed K R t)
    p = q ∧ Lower.children s p = Lower.children t q := by
  obtain ⟨w,len,reach⟩ := observedList K R 0 (Nat.zero_le _) (if bit R 0 = 0 then false else true)
  have atTip (u : MachineState) : ptr u w = chosen R 0 (observed K R u) := by
    rw [reach,chosen]
    split <;> rfl
  have a := e w (by omega) (by omega)
  rw [atTip,atTip] at a
  exact ⟨a.1,a.2.2.2⟩

theorem ownerWords {K : Fin 4} {s t i j : MachineState}
    (a : TreeEq (top (owner K)) s i) (b : TreeEq (top (owner K)) t j)
    (e : TreeEq (top (owner K)) s t) (R q : ℕ) (le : q ≤ top (owner K)) :
    PathWire.ownerNode K R (observed K R s) i q =
      PathWire.ownerNode K R (observed K R t) j q := by
  let k := top (owner K)-q
  obtain ⟨w,len,reach⟩ := observedList K R k (Nat.sub_le _ _)
    (if bit R k = 0 then true else false)
  have sib (u : MachineState) : ptr u w = sibling R k (observed K R u) := by
    rw [reach,sibling]
    split <;> rfl
  have lo : 1 ≤ w.length := by unfold k at len; omega
  have hi : w.length ≤ top (owner K)+1 := by omega
  have z := (a.symm.trans (e.trans b)) w lo hi
  change PathWire.words i (sibling R k (observed K R s)) =
    PathWire.words j (sibling R k (observed K R t))
  rw [← sib s,← sib t,(a w lo hi).1,(b w lo hi).1]
  exact Prod.ext z.2.1 z.2.2.1

#print axioms observedList
#print axioms TreeEq.tip
#print axioms ownerWords
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem Receipt.Shared.ownerPath {l r : Receipt} (same : l.Shared r)
    (e : OwnerRead.TreeEq (OwnerRead.D l.x) l.v r.v) (q : ℕ) (le : q ≤ OwnerRead.D l.x) :
    l.ownNode q = r.ownNode q := by
  have right := r.offer.ownerTrees.1
  unfold OwnerRead.D at right
  rw [← same.place] at right
  unfold Receipt.ownNode
  rw [← same.place,← same.row]
  exact OwnerRead.ownerWords l.offer.ownerTrees.1 right e l.x.rowIndex q le

#print axioms Receipt.Shared.ownerPath
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
