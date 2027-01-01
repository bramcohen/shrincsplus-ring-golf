import Uniform2752ReaderBill

/-!
# Entry 34 (`1.1.1.13.2.2.5`): `ActiveSuffixBill`

Exact rational suffix sum + mark indicator bounded by `ServiceTag.bill`
(`SuffixSource2752.md`).
-/

set_option autoImplicit false

open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
open scoped ENNReal Classical

private theorem ind_pay {P H : Prop} [Decidable H] (h : P → H) :
    castQ (ind P) ≤ if H then 1 else 0 := by
  by_cases hp : P
  · simp [castQ, ind, hp, h hp]
  · simp [castQ, ind, hp]

theorem Ready2752.ActiveSuffixBill.checked
    {q : ℕ} (s : ServiceTag q)
    (g : Game Answer) (u : ReaderAtom q) :
    castQ (s.rateSum g u + ind (s.marked g u)) ≤ s.bill g u := by
  have fee : castQ (s.rateSum g u) ≤ s.suffixFee u.2.2 (s.cleanCore g u) :=
    cast_sum_le (fun j : Fin (q-4) =>
      (s.tick u.2.2 (s.cleanCore g u) (Suffix.idx j)).rate.fee) Finset.univ
  have flag : s.marked g u →
      signal g (s.terminalCore g u) ∨ s.suffixHit u.2.2 (s.cleanCore g u) := id
  rw [add_comm]
  exact (castQ_subadd _ _).trans (add_le_add (ind_pay flag) fee)

#print axioms Ready2752.ActiveSuffixBill.checked
