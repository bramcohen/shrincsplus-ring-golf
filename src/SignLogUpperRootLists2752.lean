import SignLogUpperNodes2752

/-! See SignLogUpperParts2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Uniform2752.CapRowBounds (rowMod)
open UpperModel (agreeAt)
variable {Q : Type} {k : Fin 4}

theorem agrees_eq (m : ℕ) (pos : 0 < m) (small : m ≤ 512) : agrees m = agreeAt m := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [agrees,beq_iff_eq,agreeAt,decide_eq_true_eq]
  change color m x = color m y ↔ shade m x = shade m y
  constructor
  · intro e
    have nx := shade_lt x pos
    have ny := shade_lt y pos
    have h := congrArg BitVec.toNat e
    simp only [color,BitVec.toNat_ofNat] at h
    omega
  · intro e
    rw [color,color,e]

theorem root_test (mod : LogHeap.modulus l 1 = rowMod k.val) :
    agrees (LogHeap.modulus l 1) = rootAgree k := by
  have bounds := modulus_root l
  rw [agrees_eq _ bounds.1 (by omega),mod]
  rfl

def AtTree (l : Layer) (I : Inputs) (h : Hash) (z : Q → Ans) (j : ℕ)
    (T : TreeModel Q Label) : Prop :=
  ∀ ys, T.evalPhys z = some ys → Part l I h j ys

theorem root_lists_with_children [DecidableEq Q] (T : RootModel Q Label k) (z : Q → Ans)
    (mod : LogHeap.modulus l 1 = rowMod k.val) (idLabel : ∀ x, T.toLabel x = x)
    (left : AtTree l I h z 2 T.left) (right : AtTree l I h z 3 T.right)
    (good : (T.rootOf z).Good k) (safe : ¬ T.ovfOf z) :
    ∃ L R M, T.left.evalPhys z = some L ∧ T.right.evalPhys z = some R ∧
      M 2 = L ∧ M 3 = R ∧ Catalog l I h M ∧
      (T.rootOf z).order k <+: (line l M 1).allPairs.map pack := by
  obtain ⟨L,R,hl,hr,_,_,_,_,_,_,_,_,_,_,_,_,_,order,_,_⟩ := T.good_descendants z good
  obtain ⟨M,ml,mr,all⟩ := parts_root (left L hl) (right R hr)
  have ident (xs : List Label) : xs.map T.toLabel = xs := by
    have eq : (fun x => T.toLabel x) = id := funext idLabel
    rw [show (⇑T.toLabel) = id from eq,List.map_id]
  refine ⟨L,R,M,hl,hr,ml,mr,catalog_of_nodes all ?_,?_⟩
  · intro j child m
    have one : j / 2 = 1 := by omega
    rw [one,mod]
    intro b hb
    have limits := T.not_ovf_prefix_bucket_le z safe hl hr b hb m
    rw [ident,ident] at limits
    rcases child with rfl|rfl
    · rw [ml]; exact limits.1
    · rw [mr]; exact limits.2
  · have eq : line l M 1 = ⟨rootAgree k,L,R⟩ := by
      change Line.mk (agrees (LogHeap.modulus l 1)) (M 2) (M 3) = _
      rw [root_test mod,ml,mr]
    rw [eq,order,ident,ident]
    exact List.take_prefix _ _

theorem root_lists [DecidableEq Q] (T : RootModel Q Label k) (z : Q → Ans)
    (mod : LogHeap.modulus l 1 = rowMod k.val) (idLabel : ∀ x, T.toLabel x = x)
    (left : AtTree l I h z 2 T.left) (right : AtTree l I h z 3 T.right)
    (good : (T.rootOf z).Good k) (safe : ¬ T.ovfOf z) :
    ∃ M, Catalog l I h M ∧ (T.rootOf z).order k <+: (line l M 1).allPairs.map pack := by
  obtain ⟨_, _, M, _, _, _, _, catalog, prefix⟩ :=
    root_lists_with_children T z mod idLabel left right good safe
  exact ⟨M, catalog, prefix⟩

#print axioms agrees_eq
#print axioms root_test
#print axioms root_lists_with_children
#print axioms root_lists
end Alias29.U2752.LogHeap.Logical.Upper
