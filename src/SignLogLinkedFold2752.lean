import SignLogActualSiblings2752
import VerifierSiblingFields
import VerifierPathFullModel
import VerifierOwnerClimb

/-! Ordered creation edges from SignLogLinkedCuts2752. -/
namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.Startup (Node)
open Alias29.U2752.Signer.Scan.PathWire.Selected (Opp)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open PathBudget (repeats start handoff leafIndex treeKind shallow)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Hash} {k : Fin 4} {sig : Wire.Sig2752 k} {o : Opp}
  {n : ℕ} {j : Fin 36} {d b : Word} {x z : Node}

def Label (k : Fin 4) (o : Opp) (j : Fin 36) (x : Node) : Prop :=
  x.toNat % 2^120 % Wire.pathMod k j = o.val j % 2^120 % Wire.pathMod k j

def pairAt (o : Opp) (j : Fin 36) (d : Word) (x : Node) :=
  Last.ordered d x (BitVec.ofNat 128 (o.val j))

theorem Label.read (a : Label k o j x) (eq : sig.path = o.fields k) :
    recover (Wire.pathMod k j) (sig.path j).val x.toNat = o.val j ∧
    Sibling.Good (Wire.pathMod k j) (sig.path j).val x.toNat := by
  rw [eq]
  exact ⟨Wire.recover_pathField k j (o.small j) a, Sibling.matched k j (o.small j) a⟩

def Fold (h : Hash) (k : Fin 4) (o : Opp) (kind tree : Word) :
    ℕ → Fin 36 → Word → Word → Node → Node → Prop
  | 0, _, _, _, x, z => x = z
  | n+1, j, d, b, x, z => Label k o j x ∧
    Fold h k o kind tree n (j+1) (d >>> 1) (b+1)
      (PathMerge.parent (h (mkQuery 1 le_rfl
        (PathFold.words kind tree d b (pairAt o j d x))))) z

theorem Fold.eval {kind tree : Word} (f : Fold h k o kind tree n j d b x z)
    (eq : sig.path = o.fields k) :
    (PathFold.eval h sig kind tree n j d b x).node = some z := by
  induction n generalizing j d b x with
  | zero =>
    change x = z at f
    subst x
    rfl
  | succ n ih =>
    rw [Fold] at f
    obtain ⟨recov,good⟩ := f.1.read eq
    have valid : PathFold.valid sig j x := good
    rw [PathFold.eval, if_pos valid]
    have children_eq : PathFold.children sig j d x = pairAt o j d x := by
      unfold PathFold.children pairAt
      rw [recov]
    simp only [PathFold.Report.prepend,PathFold.query,children_eq]
    have step := ih f.2
    exact step

def Owner (h : Hash) (k : Fin 4) (o : Opp) (tree : ℕ) :
    ℕ → Fin 36 → Word → Node → Node → Prop
  | 0, _, _, x, z => x = z
  | n+1, j, d, x, z => Label k o j x ∧
    let p := pairAt o j d x
    Owner h k o tree n (j+1) (d >>> 1)
      (PathMerge.parent (h (PathMerge.circuit 6 0 tree (d.toNat / 2) j.val 0
        (p.1.setWidth 129) (p.2.setWidth 129)).query)) z

theorem Owner.climb {tree : ℕ} (f : Owner h k o tree n j d x z)
    (eq : sig.path = o.fields k) : LoadedPath.climb h sig tree n j d x = z := by
  induction n generalizing j d x with
  | zero => exact f
  | succ n ih =>
    rw [Owner] at f
    have recov := (f.1.read eq).1
    rw [LoadedPath.climb]
    have children_eq : LoadedPath.children sig j d x = pairAt o j d x := by
      unfold LoadedPath.children pairAt
      rw [recov]
    simp only [LoadedPath.query,children_eq]
    have step := ih f.2
    exact step

theorem Owner.ordered {tree : ℕ}
    (f : Owner h k o tree (repeats k 0) (start k 0) d x z)
    (eq : sig.path = o.fields k) (last : Label k o (handoff k 0) z) :
    LoadedPath.ordered h sig tree d x = pairAt o (handoff k 0) (d >>> repeats k 0) z := by
  simp only [LoadedPath.ordered,f.climb eq,LoadedPath.children,(last.read eq).1,pairAt]

#print axioms Label.read
#print axioms Fold.eval
#print axioms Owner.climb
#print axioms Owner.ordered
end Alias29.U2752.Verifier.Reference.Selected
