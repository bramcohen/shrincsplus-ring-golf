import SignLogCapPop2752
import SignLogCapAlternation2752

/-! See docs/reduction/SignLogCapSweep2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (Index Root pack width)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.Stream (Model Run Complete)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog (image)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {S U : Type} {r : Model S U} {h : Hash} {cut : MachineState → Prop}
    {B : S → List RowLabel → Prop} {P : S → Prop} {f : RowLabel → Index}
    {xs : List RowLabel} {s : S}

/-- The caller reaches a labelled scan on each nonempty suffix.
Its continuation only has to handle the actual partner exit. -/
structure Sweep (r : Model S U) (h : Hash) (cut : MachineState → Prop)
    (f : RowLabel → Index) (P : S → Prop) (B : S → List RowLabel → Prop) : Prop where
  empty : ∀ s, B s [] → P s
  seek : ∀ s x xs, B s (x::xs) →
    ∃ w ps d, Layout w ps ∧ Contents w (Scan.selected w) ps d (x::xs) ∧
      ∀ t k, Prefix image h cut w t k → k ≤ 13 → Popped w t ps d x xs →
        ∃ u, r.emit s (f x) u ∧ ∀ v, r.resume u v → B v xs

theorem Sweep.run (sweep : Sweep r h cut f P B) (clear : Clear cut) (start : B s xs)
    (n : ℕ) : Run r P s n (xs.map f) := by
  induction xs generalizing s n with
  | nil => exact .endAt (sweep.empty s start)
  | cons x xs ih =>
    cases n with
    | zero => exact .cut
    | succ n =>
      obtain ⟨w,ps,d,layout,data,route⟩ := sweep.seek s x xs start
      obtain ⟨t,k,pre,limit,out⟩ := pop clear h layout data
      obtain ⟨u,emit,next⟩ := route t k pre limit out
      exact .step emit (fun v step => ih (next v step) n)

variable {root : Root} {i : Fin 4} {tag : RowLabel → Fin 128} {A : ℕ → S → Prop}

structure Dispatch (r : Model S U) (h : Hash) (cut : MachineState → Prop)
    (root : Root) (i : Fin 4) (tag : RowLabel → Fin 128) (A : ℕ → S → Prop) : Prop where
  left : ∀ j, j < width i.val → ∀ s, A (2*j) s →
    match root.left[j]? with
    | none => A (2*j+1) s
    | some x => ∃ B, Sweep r h cut (fun y => pack (x,y)) (A (2*j+1)) B ∧
        B s (group tag (tag x) (root.right.take j))
  right : ∀ j, j < width i.val → ∀ s, A (2*j+1) s →
    match root.right[j]? with
    | none => A (2*j+1+1) s
    | some y => ∃ B, Sweep r h cut (fun x => pack (x,y)) (A (2*j+1+1)) B ∧
        B s (group tag (tag y) (root.left.take (j+1)))

theorem Dispatch.alternating (a : Dispatch r h cut root i tag A) (clear : Clear cut) :
    Alternating r root i tag A := by
  constructor
  · intro j small s start
    have go := a.left j small s start
    unfold leftPairs
    cases eq : root.left[j]? with
    | none =>
      rw [eq] at go
      exact .endAt go
    | some x =>
      rw [eq] at go
      obtain ⟨B,sweep,first⟩ := go
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact sweep.run clear first _
  · intro j small s start
    have go := a.right j small s start
    unfold rightPairs
    cases eq : root.right[j]? with
    | none =>
      rw [eq] at go
      exact .endAt go
    | some y =>
      rw [eq] at go
      obtain ⟨B,sweep,first⟩ := go
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact sweep.run clear first _

theorem Dispatch.complete (a : Dispatch r h cut root i tag A) (clear : Clear cut)
    (agree : Agrees root tag) (init : A 0 s) : Complete r s (root.order i) :=
  ((a.alternating clear).rounds agree).complete init

end
end Alias29.U2752.LogHeads.Bucket
