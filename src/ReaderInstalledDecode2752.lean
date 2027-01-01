import ReaderInstalledDeep2752
import Uniform2754TransportBottomFields
import Uniform2752CoupledDisj

/-! The full decoder also identifies both deep operands. ReaderInstalledProducer2752 §6. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

theorem cell_inj : Function.Injective cellVal := by
  rintro ⟨⟨p,j,i,d⟩,x,y⟩ ⟨⟨p',j',i',d'⟩,x',y'⟩ eq
  simp only [cellVal] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Bottom.packet_indices_eq (Fin.ext eq)
  simp only [Bottom.packet] at eq
  exact Prod.ext rfl (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem encode_eq (c : DCell) : cellVal c = (deepQuery c).2.toNat := by
  have bound : cellVal c < 2^512 := (Bottom.packet _ _ _ _ _ _).isLt
  change cellVal c = (BitVec.ofNat 512 (cellVal c)).toNat
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem decode (Δ : Deep CappedWriter.size Empty) (c : DCell)
    (ok : kind Δ c.1 ≠ .out) : deepAt Δ (deepQuery c) = some c := by
  unfold deepAt
  split
  · next h =>
    exact congrArg some (cell_inj (h.choose_spec.2.2.trans (encode_eq c).symm))
  · next h => exact (h ⟨c,ok,rfl,encode_eq c⟩).elim

def seedCell (sk : SecretKey) (l : Loc) : DCell :=
  (l, ⟨sk.toNat / 2^128, by have := sk.isLt; omega⟩, 0)

theorem seed_indices {l : Loc} (seed : form l = .seed) :
    l.2.1.val = 45 ∧ l.2.2.2.val = 35 := by
  unfold form kind at seed
  split_ifs at seed <;> cases seed
  assumption

theorem seed_gen (sk : SecretKey) (l : Loc) (seed : form l = .seed) :
    Gen sk (deepQuery (seedCell sk l)) := by
  let c := seedCell sk l
  let q := deepQuery c
  have low : q.2.toNat % 256 = 231 := (encode_eq c) ▸ deep_low c
  have ns : ¬ Salt q := by intro s; have := s.2.1; omega
  have nc : ¬ Coef q := by intro s; have := s.2.1; omega
  obtain ⟨row,deg⟩ := seed_indices seed
  refine .inr ⟨ns,.inr ⟨rfl,l.1,l.2.2.1,c.2.1,c.2.2,?_⟩,?_⟩
  · have r : l.2.1 = Bottom.row45 := Subtype.ext row
    have e : l.2.2.2 = (⟨35,by decide⟩ : Bottom.Degree) := Fin.ext deg
    rw [← r,← e]
    exact encode_eq c
  · change candS q = _
    rw [candS,if_neg nc]
    change (deepQuery c).2.toNat / 2^383 = _
    rw [← encode_eq]
    have hr := l.2.1.property
    simp only [c,seedCell,cellVal,Bottom.packet,Bottom.serial,Fin.val_zero]
    omega

#print axioms cell_inj
#print axioms encode_eq
#print axioms decode
#print axioms seed_indices
#print axioms seed_gen
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
