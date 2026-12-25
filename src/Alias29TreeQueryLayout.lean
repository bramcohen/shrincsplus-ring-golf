import Alias29TreePackets
import Alias29PkQueries
import HonestSaltHistory

/-! Section 3.2. The low byte of the first query word distinguishes tree
packets from message queries. This test is independent of the address,
payload, high-bit mask and number of circuit blocks. -/

namespace Alias29.U2752.TreeQuery
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.Images Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Wire
set_option autoImplicit false

def tag (q : Query) : Nat := (unpackWord q.2 0).toNat % 256

theorem tag_mk (b : Nat) (hb : 1 ≤ b) (w : Nat → Word) :
    tag (mkQuery b hb w) = (w 0).toNat % 256 := by
  rw [tag, query_word b hb w (show 0 < 8*b by omega)]

theorem packed (t k l x y j m : Nat) :
    (packHdr0 t k l x y j m).toNat % 256 = t % 256 := by
  rw [packHdr0, BitVec.toNat_ofNat]
  omega

theorem circuit (b : Nat) (hb : 1 ≤ b) (k l addr x y j : Nat) (nodes : List Node) :
    tag (wireCircuit b hb k l addr x y j nodes) = 0 := by
  rw [wireCircuit, tag_mk, if_pos rfl, packed]
  rfl

theorem prf (bgs : Bool) (l addr x y : Nat) (sk : BitVec 128) :
    tag (wirePrf bgs l addr x y sk) = 1 := by
  rw [wirePrf, tag_mk, if_pos rfl, packed]
  rfl

theorem merge (p : Startup.Node × Startup.Node) : tag (Pk.merge p) = 0 := by
  rw [Pk.merge, tag_mk]
  change (0x80003200#64).toNat % 256 = 0
  decide

theorem repeatQ (j : Nat) (a : BitVec 256) : tag (Pk.repeatQ j a) = 0 := by
  rw [Pk.repeatQ, tag_mk]
  change (Pk.header j).toNat % 256 = 0
  rw [Pk.header, BitVec.toNat_ofNat]
  omega

theorem seed_tag (s : MachineState) : tag (seed s) = 2 := by
  rw [seed, block, tag_mk]
  rfl

theorem message_tag (s : MachineState) (r : Salt) : tag (message s r) = 3 := by
  rw [message, block, tag_mk]
  rfl

/-- Check the program one call at a time. The continuation must be
checked for every answer, including alternatives of an adaptive search. -/
inductive Calls {α : Type} (allowed : Query → Prop) : OracleComp HashSpec α → Prop where
  | done (x : α) : Calls allowed (pure x)
  | ask {q : Query} {f : BitVec 256 → OracleComp HashSpec α} (ok : allowed q)
      (next : ∀ a, Calls allowed (f a)) : Calls allowed (hQuery q >>= f)

variable {α β : Type} {P Q : Query → Prop} {p : OracleComp HashSpec α} {q : Query}

theorem Calls.query (ok : P q) : Calls P (hQuery q) := by
  simpa only [bind_pure] using (Calls.ask (f := pure) ok (fun a => .done a))

theorem Calls.bind {f : α → OracleComp HashSpec β} (run : Calls P p)
    (next : ∀ x, Calls P (f x)) : Calls P (p >>= f) := by
  induction run with
  | done x => rw [pure_bind]; exact next x
  | ask ok _ ih => rw [bind_assoc]; exact .ask ok ih

theorem Calls.map (run : Calls P p) (f : α → β) : Calls P (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact run.bind fun x => .done _

theorem Calls.mono (run : Calls P p) (incl : ∀ r, P r → Q r) : Calls Q p := by
  induction run with
  | done x => exact .done x
  | ask ok _ ih => exact .ask (incl _ ok) ih

theorem Calls.seq {f : Nat → OracleComp HashSpec α} (safe : ∀ i, Calls P (f i))
    (n i : Nat) : Calls P (seqM f n i) := by
  induction n generalizing i with
  | zero => exact .done _
  | succ n ih =>
    rw [seqM]
    exact (safe i).bind fun _ => (ih _).bind fun _ => .done _

attribute [local irreducible] footprint

theorem Calls.mem (run : Calls P p)
    (hq : q ∈ footprint (liftM p : OracleComp World α)) : P q := by
  induction run with
  | done x =>
    change q ∈ footprint (pure x) at hq
    simp at hq
  | @ask r f ok _ ih =>
    simp only [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_bind] at hq
    change q ∈ footprint ((liftM (World.query (.inr r)) : OracleComp World _) >>=
      fun a => liftM (f a)) at hq
    rcases (mem_footprint_query_inr r _ q).mp hq with eq | ⟨a,ha⟩
    · exact eq.symm ▸ ok
    · exact ih a ha

#print axioms tag_mk
#print axioms packed
#print axioms circuit
#print axioms prf
#print axioms merge
#print axioms repeatQ
#print axioms seed_tag
#print axioms message_tag
#print axioms Calls.query
#print axioms Calls.bind
#print axioms Calls.map
#print axioms Calls.mono
#print axioms Calls.seq
#print axioms Calls.mem
end Alias29.U2752.TreeQuery
