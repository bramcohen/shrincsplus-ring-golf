import ReaderLinkPackets2752
import HypertreeLeafAnswer
import Alias29PkValues

/-! ReaderLinkPolicy2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.U2752
open _root_.Alias29.Images

structure Records where
  W : Query → BitVec 256
  first : ℕ → ℕ → ℕ → ℕ → Option Query
  node : ℕ → ℕ → ℕ → Option (BitVec 129)
  pair : Startup.Node × Startup.Node

namespace Records
variable (R : Records)

def keyA := R.W (Pk.merge R.pair)
def keyB := R.W (Pk.repeatQ 0 R.keyA)
def keyC := R.W (Pk.repeatQ 1 R.keyB)

def prescribed (q : Query) : Option Answer :=
  match classifyQuery q with
  | .htLeafFirst l t i => (R.first l t i (nonceOf q)).map (fun r => (R.W r).toFin)
  | .pkMerge => some R.keyA.toFin
  | .pkRepeat0 => some R.keyB.toFin
  | _ => none

def rule := packetRule R.prescribed

def projection (y : BitVec 129) := (y.toNat % 2^119, y.toNat / 2^119)

def doubleSpec (q : Query) : Option (ℕ × ℕ) :=
  match classifyQuery q with
  | .htLeafAgain l t i => (R.node l t i).map projection
  | _ => none

def tripleSpec (q : Query) : Option ℕ :=
  match classifyQuery q with
  | .pkRepeat1 => some (R.keyC.toNat % Pk.PK_MOD)
  | _ => none

def two := targets2 R.doubleSpec
def three := targets3 R.tripleSpec

theorem unique {q : Query} {a b : Answer}
    (ha : R.prescribed q = some a) (hb : R.prescribed q = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

theorem leaf_prescribed (p : Packet) :
    R.prescribed p.query =
      (R.first p.layer.val p.tree.toNat (p.leaf % 4096) p.nonce.val).map
        (fun r => (R.W r).toFin) := by
  rw [prescribed, (leaf_input p).1, (leaf_input p).2]

theorem key_prescribed (p : Startup.Node × Startup.Node) (a : BitVec 256) :
    R.prescribed (Pk.merge p) = some R.keyA.toFin ∧
    R.prescribed (Pk.repeatQ 0 a) = some R.keyB.toFin := by
  constructor
  · rw [prescribed, classify_merge]
  · rw [prescribed, (classify_repeat a).1]

theorem successor_match (q r s : Query) (a b : BitVec 256)
    (hit : R.prescribed q = some b.toFin)
    (hq : step q a = some s) (hr : step r b = some s) :
    R.prescribed q = some a.toFin := by
  have same := (step_payload q a s hq).symm.trans (step_payload r b s hr)
  rw [same, hit]

theorem node_test (l : Fin 4) (width : LeafAnswer.width l = 119)
    (b : BitVec 256) (y : BitVec 129) :
    test2 (projection y) b ↔ LeafAnswer.node l b = y := by
  have eq : LeafAnswer.node l b = y ↔ (LeafAnswer.node l b).toNat = y.toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [eq, LeafAnswer.node_nat]
  simp only [test2, projection, LeafAnswer.value, width, LeafAnswer.residue,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
  omega

theorem key_test (p : Startup.Node × Startup.Node) (c : BitVec 256)
    (eq : Pk.pkRootOf p c = Pk.pkRootOf R.pair R.keyC) :
    test3 (R.keyC.toNat % Pk.PK_MOD) c := by
  have h := congrArg BitVec.toNat eq
  rw [Pk.pkRootOf_nat, Pk.pkRootOf_nat] at h
  have hp := Pk.pkSumOf_lt p.1 p.2
  have hr := Pk.pkSumOf_lt R.pair.1 R.pair.2
  change c.toNat % Pk.PK_MOD = _
  omega

theorem leaf_mem (p : Packet) (a b : BitVec 256) (y : BitVec 129)
    (sel : R.node p.layer.val p.tree.toNat (p.leaf % 4096) = some y)
    (width : LeafAnswer.width p.layer = 119) (eq : LeafAnswer.node p.layer b = y) :
    b.toFin ∈ R.two.values (some (p.repeatQuery a)) := by
  have h : R.doubleSpec (p.repeatQuery a) = some (projection y) := by
    simp only [doubleSpec, (leaf_repeat p a).1, sel, Option.map_some]
  unfold two targets2
  rw [mem_lift _ _ _ _ h]
  exact (node_test p.layer width b y).2 eq

theorem key_mem (p : Startup.Node × Startup.Node) (b c : BitVec 256)
    (eq : Pk.pkRootOf p c = Pk.pkRootOf R.pair R.keyC) :
    c.toFin ∈ R.three.values (some (Pk.repeatQ 1 b)) := by
  have h : R.tripleSpec (Pk.repeatQ 1 b) = some (R.keyC.toNat % Pk.PK_MOD) := by
    rw [tripleSpec, (classify_repeat b).2]
  unfold three targets3
  rw [mem_lift _ _ _ _ h]
  exact R.key_test p c eq

#print axioms unique
#print axioms leaf_prescribed
#print axioms key_prescribed
#print axioms successor_match
#print axioms node_test
#print axioms key_test
#print axioms leaf_mem
#print axioms key_mem
end Records
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
