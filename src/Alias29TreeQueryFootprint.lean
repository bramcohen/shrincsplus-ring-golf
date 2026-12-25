import Alias29TreeQueryLayout
import Uniform2752TopKey

/-! Section 3.2. Build the tag check from the tree operations. The
application must identify the plan's actual tree computation. The key
event only runs the tree, whereas the tagged program runs the three
root calls on success and on the fallback branch. -/

namespace Alias29.U2752.TreeQuery
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.Images Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Wire
open Alias29.U2752.Keygen
set_option autoImplicit false

abbrev Tree {α : Type} (p : OracleComp HashSpec α) := Calls (fun q => tag q < 2) p

/-- Coefficient requests of `coefsM`, with any group size. -/
theorem coefficients (l tr group count : Nat) (key : BitVec 128) :
    Tree (seqM (fun j => hQuery (wirePrfHt l tr group j key)) count 0) := by
  apply Calls.seq
  intro i
  apply Calls.query
  dsimp only [wirePrfHt]
  rw [prf]
  decide

theorem node (b : Nat) (hb : 1 ≤ b) (k l addr x y j : Nat) (nodes : List Node) :
    Tree (hQuery (wireCircuit b hb k l addr x y j nodes)) := by
  apply Calls.query
  rw [circuit]
  decide

/-- Covers both the singleton packet in `htChainM` and the three-node
packet in `foldChainM`. The next input may depend on the entire answer. -/
theorem chain (p : Nat → Nat → Node → OracleComp HashSpec Node)
    (l tr leaf ch : Nat) (payload : Nat → Node → List Node) (decode : BitVec 256 → Node)
    (endAt : ∀ i x, p i 0 x = pure x)
    (step : ∀ i n x, p i (n+1) x =
      hQuery (wireCircuit 1 (by decide) 0 l tr leaf ch i (payload i x)) >>=
        fun a => p (i+1) n (decode a))
    (i n : Nat) (x : Node) : Tree (p i n x) := by
  induction n generalizing i x with
  | zero => rw [endAt]; exact .done _
  | succ n ih =>
    rw [step]
    exact (node _ _ _ _ _ _ _ _ _).bind fun _ => ih _ _

/-- The second call of a doubled leaf uses a circuit header with a
different kind and an answer payload instead of a node list. -/
theorem packed_call (w : Nat → Word) (k l x y j mask : Nat)
    (first : w 0 = packHdr0 TAG_CIRCUIT k l x y j mask) :
    Tree (hQuery (mkQuery 1 (by decide) w)) := by
  apply Calls.query
  rw [tag_mk, first, packed]
  decide

/-- The recursion equations of `Routines.loop` with `Routines.prepare`
unfolded. Only the first 35 groups and 412 leaves need checking.
Use `Calls.bind` with the search callback to cover `Routines.compute`. -/
theorem leaves {V : Type} (coeff : Nat → OracleComp HashSpec (List Nat))
    (leaf : Nat → List Nat → OracleComp HashSpec V)
    (loop : Nat → Nat → List Nat → List V → OracleComp HashSpec (List V))
    (stop : ∀ i co xs, loop 0 i co xs = pure xs)
    (step : ∀ k i co xs, loop (k+1) i co xs =
      (if i%12 = 0 then coeff (i/12) else pure co) >>= fun a =>
        leaf i a >>= fun v => loop k (i+1) a (xs++[v]))
    (groups : ∀ g < 35, Tree (coeff g))
    (nodes : ∀ i < 412, ∀ co, Tree (leaf i co)) :
    Tree (loop 412 0 [] []) := by
  suffices ∀ k i, i+k = 412 → ∀ co xs, Tree (loop k i co xs) from this _ _ rfl _ _
  intro k
  induction k with
  | zero =>
    intro i _ co xs
    rw [stop]
    exact .done _
  | succ k ih =>
    intro i hi co xs
    rw [step]
    have prep : Tree (if i%12 = 0 then coeff (i/12) else pure co) := by
      split
      · exact groups _ (by omega)
      · exact .done _
    exact prep.bind fun a => (nodes i (by omega) a).bind fun _ => ih (i+1) (by omega) _ _

theorem root (p : Startup.Node × Startup.Node) : Tree (Pk.root p) := by
  have initial : Tree (hQuery (Pk.merge p)) := Calls.query (by rw [merge]; decide)
  have again (j : Nat) (a : BitVec 256) : Tree (hQuery (Pk.repeatQ j a)) :=
    Calls.query (by rw [repeatQ]; decide)
  unfold Pk.root Pk.repeats
  exact initial.bind fun a => (again 0 a).bind fun b => (again 1 b).bind fun _ => .done _

attribute [local irreducible] footprint
variable {α : Type} {p : OracleComp HashSpec α} {d : Plan α} {sk : SecretKey}

/-- No tree call, even on a branch selected by an arbitrary combination
of earlier answers, has the message header. -/
theorem separate (s : MachineState) (run : Tree p) :
    ∀ q ∈ footprint (liftM p : OracleComp World α), q ∉ Set.range (message s) := by
  rintro _ hq ⟨r,rfl⟩
  have lt : tag (message s r) < 2 := run.mem hq
  rw [message_tag] at lt
  omega

theorem lost (s : MachineState) (run : Tree (d.tree sk)) :
    ∀ q ∈ footprint (liftM (d.lost sk) : OracleComp World Bool),
      q ∉ Set.range (message s) :=
  separate s (run.map Option.isNone)

theorem tagged (s : MachineState) (run : Tree (d.tree sk))
    (finish : ∀ a, ∃ pair, d.root a = Pk.root pair) :
    ∀ q ∈ footprint (liftM (d.tagged sk) : OracleComp World _),
      q ∉ Set.range (message s) := by
  apply separate
  unfold Plan.tagged
  apply run.bind
  intro x
  obtain ⟨pair, eq⟩ := finish (x.getD d.fallback)
  rw [eq]
  exact (root pair).map _

/-- A visit can also repeat the seed or the current message query.
No assumption on the answers or on injectivity of the index is needed. -/
theorem visit (s : MachineState) (h : Hash) {fuel n : Nat} (hn : n < fuel)
    (run : Calls (fun q => tag q ≤ 2 ∨ q = index s h (fuel - (n+1))) p) :
    ∀ q ∈ footprint (liftM p : OracleComp World α), q ∈ Set.range (message s) →
      ∃ i < fuel - n, q = index s h i := by
  rintro q hq mem
  rcases run.mem hq with low | eq
  · obtain ⟨r,rfl⟩ := mem
    rw [message_tag] at low
    omega
  · exact ⟨_, by omega, eq⟩

#print axioms coefficients
#print axioms node
#print axioms chain
#print axioms packed_call
#print axioms leaves
#print axioms root
#print axioms separate
#print axioms lost
#print axioms tagged
#print axioms visit
end Alias29.U2752.TreeQuery
