import SignOwnerSeekFunds

/-! The machine path records the owner inputs, control area and
retained walk frame. Every append spends part of the list allowance. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
variable {d e : Nat → Nat} {q : Hash} {v w : MachineState} {a b : Nat}
open Lazy (source peer count)
open Attached.Route (WalkFrame OwnerInputs)

structure Path (h : Height) (q : Hash) (s t : MachineState) : Prop where
  paid : ∃ b, MenuMiss.Path q s t b ∧ remaining h t + b ≤ remaining h s
  inputs : OwnerInputs s t
  walk : ∀ {A : Word → Prop}, (∀ x, A x → Retained x) → WalkFrame A s t
  control : ∀ x : Word, 0x100000 ≤ x.toNat → x.toNat < 0x101000 → t.getMem x = s.getMem x

theorem Path.debit (a : Path h q s t) : remaining h t ≤ remaining h s := by
  obtain ⟨_,_,_⟩ := a.paid
  omega

theorem Path.trans (x : Path h q s t) (y : Path h q t u) : Path h q s u := by
  obtain ⟨b,p,hb⟩ := x.paid
  obtain ⟨z,r,hz⟩ := y.paid
  exact ⟨⟨b+z,p.trans r,by omega⟩,x.inputs.trans y.inputs,
    fun a => (x.walk a).trans (y.walk a),fun i lo hi =>
      (y.control i lo hi).trans (x.control i lo hi)⟩

theorem Path.steps (x : Steps image s a b t) (f : Kept s t) : Path h q s t :=
  ⟨⟨0,.steps x,(kept h f).le⟩,fun i _ => congrFun f.mem i,
    fun _ => WalkFrame.kept f,fun i _ _ => congrFun f.mem i⟩

theorem Path.scan (x : Steps image s a b t) (f : Scanned h s t c j n k r) : Path h q s t := by
  have lt : j < 128 := by have := f.row.high; omega
  have z := f.result.change
  exact ⟨⟨0,.steps x,(changed h z lt).le⟩,z.inputs lt,fun support => z.frame lt support,
    fun i _ hi => z.outside lt i (.inl hi)⟩

theorem Path.menu (v : Active h s c) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (x : Served h q s u t c j) (room : endAt s j < limitAt s j) : Path h q s t := by
  have price := Menu.price_cases (OwnerMenu.args s (baseAt j) (beginAt s j) (c j)) s
  have bill := charge_tip v leaf hi x room
  refine ⟨⟨_,x.path,by omega⟩,x.inputs,fun support => menu_walk x.entry x.result support,?_⟩
  intro i lo lt
  exact menu_keep x.entry x.result i lo (by omega) (by have := x.entry.frame_lo; omega)

theorem Path.insert (lo : 1 ≤ j) (hi : j < h.count) (x : Appended h q s t c j n k r) :
    Path h q s t :=
  ⟨⟨1,⟨_,x.path.segment⟩,(charge_hit lo hi x).le⟩,x.outside.inputs,
    fun support => x.walk support,fun i lo hi => x.outside i (by omega)⟩

#print axioms Path.trans
#print axioms Path.menu
#print axioms Path.insert
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
