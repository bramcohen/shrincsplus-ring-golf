import Uniform2752NonceUpperTrace

/-! Upper fields of a physical menu. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open Channel Channel.Live
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
attribute [local irreducible] Bank.book

def upperOperand (q : Query) : Lab :=
  let w := fun j => (unpackWord q.2 j).toNat
  Fin.ofNat (2^129) (w 2 + 2^64 * w 3 + 2^128 * (w 0 / 2^40 % 2))

variable {V C : Type} {D : Finset Query}
    (secret : C → SecretKey) (release : C → History CappedWriter.size → Query → Bool)

def withUpper (d : Menu V) (b : C) (x : Hash) : Menu V :=
  { d with
    operand := upperOperand
    chainPacket := UpperWalk.packet (secret b) x
    upperRelease := release b }

theorem upperMatchOfRows (hb : Bank.book ⊆ D) (p : P) {b c : C} {x y : Hash}
    (eq : b = c) (same : ∀ q ∈ D, Away p q → x q = y q)
    (d e : Menu V) :
    UpperMatch (withUpper secret release d b x) (withUpper secret release e c y) := by
  subst c
  intro q _
  change (upperOperand q,upperOperand (UpperWalk.packet (secret b) x q),fun es => release b es q) =
    (upperOperand q,upperOperand (UpperWalk.packet (secret b) y q),fun es => release b es q)
  rw [UpperWalk.packets hb (secret b) p x y same]

#print axioms upperOperand
#print axioms withUpper
#print axioms upperMatchOfRows
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
