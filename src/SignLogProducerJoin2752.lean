import SignLogActualSiblings2752
import VerifierSiblingFields
import VerifierPathFullModel
import VerifierOwnerClimb
import SignLogActualOffer2752
namespace Alias29.U2752.Verifier.Reference.Selected
section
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
    rw [PathFold.query,children_eq]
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
    rw [LoadedPath.query,children_eq]
    have step := ih f.2
    exact step

theorem Owner.ordered {tree : ℕ}
    (f : Owner h k o tree (repeats k 0) (start k 0) d x z)
    (eq : sig.path = o.fields k) (last : Label k o (handoff k 0) z) :
    LoadedPath.ordered h sig tree d x = pairAt o (handoff k 0) (d >>> repeats k 0) z := by
  simp only [LoadedPath.ordered,f.climb eq,LoadedPath.children,(last.read eq).1,pairAt]
end
section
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

variable {lf tree : Word} {y : Node}

def Edges (h : Hash) (k : Fin 4) (o : Opp) (l : Fin 4)
    (lf tree : Word) (x y z : Node) : Prop :=
  Fold h k o (treeKind l) tree (repeats k l.succ) (start k l.succ)
    (leafIndex l lf >>> (1 : ℕ)) (BitVec.ofNat 64 (shallow k l + 1))
    (TreeHead.result h k l lf tree x y) z

theorem Edges.climb {l : Fin 4} (f : Edges h k o l lf tree x y z)
    (eq : sig.path = o.fields k) :
    (PathFull.climb h sig l lf tree x y).value = some z :=
  Fold.eval f eq

theorem Edges.lower {i : Fin 3} (f : Edges h k o i.castSucc lf tree x y z)
    (eq : sig.path = o.fields k) (last : Label k o (handoff k i.succ) z) :
    (PathFull.lower h sig i lf tree x y).value =
      some (pairAt o (handoff k i.succ) (PathFull.direction k i.castSucc lf) z) := by
  obtain ⟨recov,good⟩ := last.read eq
  have split := (PathLast.moduli k i).2
  have low : PathLast.low sig i z < 2^120 := good.resolve_left split
  have sib : PathLast.sibling sig i z = o.val (handoff k i.succ) := by
    unfold recover at recov
    rw [if_neg split] at recov
    unfold PathLast.sibling PathLast.low Sibling.body
    exact recov
  unfold PathFull.lower
  refine (PathFull.Report.finish_iff _ _ _).mpr ⟨z,f.climb eq,?_⟩
  rw [PathFull.handoff,if_pos low,PathLast.children,sib]
  rfl

open Alias29.Images.Startup Alias29.Images.Pk
open Uniform2752.Digest (Token)

theorem root_residue (h : Hash) (dir : Word) (x y : Node) :
    (evalWithAnswerFn h (root (Last.ordered dir x y))).toNat % 5 = pkSumOf x y := by
  simp only [root, Alias29.Images.Pk.repeats, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    pkRootOf_nat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pkSumOf_lt _ _)]
  unfold Last.ordered
  split
  · rfl
  · exact congrArg (· % 5) (Nat.add_comm _ _)

theorem Edges.top {m : Token} {pk : PublicKey} (f : Edges h k o 3 lf tree x y z)
    (eq : sig.path = o.fields k) (v : Node) (bound : v.toNat < 131 * 2^120)
    (field : sig.top.val = v.toNat / 2^19 / (5 * 75723))
    (mark : m.val = v.toNat / 2^19 / 5 % 75723)
    (label : z.toNat % 2^19 = v.toNat % 2^19)
    (key : evalWithAnswerFn h (root (Last.ordered (PathFull.direction k 3 lf) z v)) = pk) :
    (PathFull.top h sig lf tree x y m pk).value = some pk := by
  have recov := Last.recover sig.top m z v pk field mark label (by rw [← key,root_residue])
  refine (PathFull.accepts_iff _ _ _ _ _ _ _ _).mpr ⟨z,f.climb eq,recov.trans_lt bound,?_⟩
  rw [PathLast.calculated,Last.pair,recov,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact key
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.Startup (Node)
open Alias29.U2752.Signer.Scan.PathWire.Selected (Opp)
open PathBudget (repeats start handoff)
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Uniform2752.CountScreen hiding row
open Keygen.RootPackets (Pair)
open FirstPlain (bits)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {h : Hash} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {P : Fin 4 → Pair} {D : (l : Fin 4) → Draw.Entry l.val}
  {o : Opp} {T E : Fin 4 → Node} {B : Fin 4 → ℕ} {X Z V : Node}

def leafWord (a : Accepted) (l : Fin 4) := BitVec.ofNat 64 (DrawEntry.leaf a l)

structure Win (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (l : Fin 4) (p : Pair) (v : Draw.Entry l.val) (t : Node) (b : ℕ) : Prop where
  decoded : Draw.decode l.val (bits h a l p) = some v
  covered : (layer l.val).Covers v.word
  carry : v.carry = b % newCT l.val
  quotient : (w.leaf l).val = b / newCT l.val
  small : b < LayerCheck.radix l
  tip : (LayerBudget.node h a w l v).extractLsb' 0 128 = t

theorem Win.combo {l : Fin 4} {p : Pair} {v : Draw.Entry l.val} {t : Node} {b : ℕ}
    (f : Win h a w l p v t b) : LayerFields.combined w l v = b := by
  rw [LayerFields.combined,f.quotient,f.carry,Nat.mul_comm,Nat.div_add_mod]

theorem Win.pass {l : Fin 4} {p : Pair} {v : Draw.Entry l.val} {t : Node} {b : ℕ}
    (f : Win h a w l p v t b) : screen w l (bits h a l p) = some v :=
  screen_some.mpr ⟨f.decoded,f.combo.trans_lt f.small,f.covered⟩

theorem Win.inputs {l : Fin 4} {p : Pair} {v : Draw.Entry l.val} {t : Node} {b : ℕ}
    (f : Win h a w l p v t b) :
    children h a w l v = ⟨leafWord a l, DrawEntry.tree a l, t, BitVec.ofNat 128 b⟩ := by
  rw [children,f.tip,f.combo]
  rfl

structure Joined (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (pk : PublicKey) (o : Opp) (P : Fin 4 → Pair) (D : (l : Fin 4) → Draw.Entry l.val)
    (X Z : Node) (T E : Fin 4 → Node) (B : Fin 4 → ℕ) (V : Node) : Prop where
  first : PathMerge.parent (RootWords.answer a w h) = X
  owner : Owner h (profileIndex a) o (OwnerRoot.location a).val
    (repeats (profileIndex a) 0) (start (profileIndex a) 0) (LoadedPath.direction a) X Z
  last : Label (profileIndex a) o (handoff (profileIndex a) 0) Z
  initial : pairAt o (handoff (profileIndex a) 0)
    (LoadedPath.direction a >>> repeats (profileIndex a) 0) Z = P 0
  win : ∀ l, Win h a w l (P l) (D l) (T l) (B l)
  paths : ∀ l, Edges h (profileIndex a) o l (leafWord a l) (DrawEntry.tree a l)
    (T l) (BitVec.ofNat 128 (B l)) (E l)
  label : ∀ i : Fin 3, Label (profileIndex a) o (handoff (profileIndex a) i.succ) (E i.castSucc)
  next : ∀ i : Fin 3, pairAt o (handoff (profileIndex a) i.succ)
    (PathFull.direction (profileIndex a) i.castSucc (leafWord a i.castSucc)) (E i.castSucc) =
      P i.succ
  bound : V.toNat < 131 * 2^120
  field : w.top.val = V.toNat / 2^19 / (5 * 75723)
  mark : (Uniform2752.Digest.layout a).2.val = V.toNat / 2^19 / 5 % 75723
  low : (E 3).toNat % 2^19 = V.toNat % 2^19
  key : evalWithAnswerFn h (Alias29.Images.Pk.root (Last.ordered
    (PathFull.direction (profileIndex a) 3 (leafWord a 3)) (E 3) V)) = pk

theorem Joined.cuts (f : Joined h a w pk o P D X Z T E B V)
    (eq : w.path = o.fields (profileIndex a)) : Cuts h a w pk P D := by
  refine ⟨?_,fun l => (f.win l).pass,?_,?_⟩
  · rw [LoadedPath.labels,f.first,f.owner.ordered eq f.last,f.initial]
  · intro i
    dsimp only
    rw [(f.win i.castSucc).inputs,← f.next i]
    exact Edges.lower (i := i) (f.paths i.castSucc) eq (f.label i)
  · dsimp only
    rw [(f.win 3).inputs]
    exact (f.paths 3).top eq V f.bound f.field f.mark f.low f.key
end
end Alias29.U2752.Verifier.Reference.Selected
