import SignMenuRoute2752
import SignUpperCounts
import SignUpperTree
import SignSavedPath

/-! One lower tree supplies the next higher row's offer. Transfer
the selected child trail and the actual unranked digits back to
the saved path caller. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (layer unrank_ok)
open Stores.UpperOffer (Tree Pair regs Snapshot)
open Stores.UpperOffer.Callback (Back Completed Resume Veto)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

variable {A : Word → Prop} {old decoded s t u : MachineState} {p : Place}
  {v : BitVec 256} {n b : Nat} {l : Layer} {pairs : Lower.Pairs}

/-- The callback target names the parent of the requested tree. -/
def parent : Layer → Tree
  | .ht2 => .three
  | .ht1 => .two
  | .ht0 => .one

theorem link (l : Layer) : (parent l).link = resultPC l := by cases l <;> rfl

/-- Scratch for a lower tree excludes the caller's words here. The
refusal counter and the output digit buffer can both change. -/
def Safe (x : Word) :=
  (x.toNat < 0x2000 ∧ x ≠ 0x18f8) ∨
  (0x10000 ≤ x.toNat ∧ x.toNat < 0x42000) ∨
  (0x420b0 ≤ x.toNat ∧ x.toNat < 0x80000) ∨ 0xff6000 ≤ x.toNat

def Preserved (s t : MachineState) :=
  ∀ x, Safe x → t.getMem x = s.getMem x

theorem Preserved.trans (f : Preserved s t) (g : Preserved t u) : Preserved s u :=
  fun x hx => (g x hx).trans (f x hx)

theorem safe_count {x : Word} (hx : CountCell x) : Safe x :=
  .inr (.inl (by have := hx.bounds; omega))

theorem safe_saved {x : Word} (hx : SavedPath.region x) : Safe x := by
  unfold SavedPath.region at hx
  right
  omega

theorem Preserved.counts (f : Preserved s t) (tab : allCounts (Bitmap.mem s)) :
    allCounts (Bitmap.mem t) :=
  allCounts.preserve tab (fun x hx => f x (safe_count hx))

theorem Preserved.saved {tree : MachineState} (f : Preserved s t)
    (d : SavedPath.Data tree s) : SavedPath.Data tree t :=
  d.transfer (fun x hx => f x (safe_saved hx))

theorem Preserved.frame (f : Preserved s t) (ok : ∀ x, A x → Safe x) : Frame A s t := by
  intro x hx
  apply f
  rcases hx with h|h|h|h|h
  · rcases h with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Safe <;> decide
    · exact .inr (.inr (.inr h))
  · unfold Bitmap.Region at h
    exact .inr (.inr (.inl (by omega)))
  · exact ok x h
  · simp only [Counter,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> unfold Safe <;> decide
  · rcases h with h|h|rfl
    · exact .inl ⟨by omega,by rintro rfl; exact absurd h (by decide)⟩
    · exact .inl ⟨by omega,by rintro rfl; exact absurd h (by decide)⟩
    · unfold Safe; decide

theorem kept (done : Completed (parent l) s t v) : Preserved s t := by
  intro x hx
  refine done.frame x ⟨?_,?_,?_,?_⟩ ?_
  · unfold Stores.UpperOffer.Outside
    unfold Safe at hx
    omega
  · unfold Safe at hx
    omega
  · unfold Safe at hx
    omega
  · rintro rfl; exact absurd hx (by unfold Safe; decide)
  · rintro rfl; exact absurd hx (by unfold Safe; decide)

/-- The search supplies the chain of child links. Each internal node
lies in the record lists above the callback spill. -/
structure Trail (p : Place) (l : Layer) (pairs : Lower.Pairs) (s : MachineState) : Prop where
  left : s.getReg .x17 = (pairs (depth p l)).1
  right : s.getReg .x18 = (pairs (depth p l)).2
  trail : Lower.Trail (lower l) (row p l) pairs s
  lists : ∀ i, i < depth p l →
    0xc0000 ≤ (Lower.chosen (lower l) (row p l) (i+1) pairs).toNat

private theorem digits (h : UpperDecode.Output (parent l) t
    (Stores.UpperOffer.Callback.index (parent l) v)) :
    ∀ i, i < count l → (Reveal.digit t i).toNat < width l i := by
  intro i hi
  have len : (layer (parent l).idx).plain + 9 = count l := by cases l <;> decide
  let j : Fin ((layer (parent l).idx).plain + 9) := ⟨i,by omega⟩
  have small := Stores.UpperOffer.Callback.small (parent l) v
  have bound := (unrank_ok (parent l).lt small).1 j
  have width_eq : (layer (parent l).idx).widths j = width l i := by
    rw [Uniform2752.CountScreen.geometry.2.2 _ (parent l).lt]
    change (if (parent l).idx % 2 = 0 then 54 else
      if (parent l).idx = 3 ∧ i = 0 then 42 else 43) = _
    cases l <;> simp [width,parent,OfferUpper.Level.idx,Reveal.Top.width]
  rw [← width_eq]
  unfold Reveal.digit Reveal.atN
  rw [Nat.mul_comm 8]
  exact (h j).trans_lt bound

theorem Trail.picked (path : Trail p l pairs s) (done : Completed (parent l) s t v)
    (hit : Back (parent l) t 1) : Picked p l pairs t := by
  refine ⟨(congrArg Snapshot.left done.snapshot).trans path.left,
    (congrArg Snapshot.right done.snapshot).trans path.right,
    ⟨path.trail.child,path.trail.other,?_⟩,
    digits (done.output (done.selected_iff.mp hit).1)⟩
  intro j hj
  let q := Lower.chosen (lower l) (row p l) (j+1) pairs
  have high : 0xc0000 ≤ q.toNat := path.lists j hj
  have small : q.toNat+24 ≤ 2^24 := (path.trail.child (j+1) hj).2.1
  have large : 0xc0000 ≤ (q+16).toNat := by
    rw [BitVec.toNat_add,show (16:Word).toNat = 16 from rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  have mem : t.getMem (q+16) = s.getMem (q+16) := by
    refine done.frame _ ⟨.inr (by omega),.inr (by omega),.inr (by omega),?_⟩ ?_
    all_goals intro e; rw [e] at large; exact absurd large (by decide)
  change Lower.children t q = _
  rw [Lower.children,mem]
  exact path.trail.next j hj

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
