import HT3LaunchLazyBottom2752

/-! The first bottom join from either actual loader. Both tip labels
are zero, so the first partner succeeds without any label premise. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000


variable {m : Mode} {h : Hash} {s t : MachineState} {seed : BitVec 128} {ra sp : Word}

def firstDraw := request 256 0 true 0

theorem first_ask (r : Loaded m h seed ra sp s) : Asking m s initialCount firstDraw := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,par⟩ := r.trace
  exact ⟨by decide,by decide,r.pc,par.frame,par.mode,par.step,par.cursor,by decide,rfl,rfl,rfl,rfl,rfl⟩

theorem first_equal {x : Nat} (p : Picked m h s s t initialCount firstDraw x)
    (r : Loaded m h seed ra sp s) : firstDraw.equal t 0 := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,stored,par⟩ := r.trace
  have zero : extractWord32 (u.getMem 0x4bbb68) 0 = 0 := BitVec.eq_of_toNat_eq stored.label
  have old : label t 0x4bbb50 = 0 := by
    change (extractWord32 (t.getMem 0x4bbb68) 0).zeroExtend 64 = _
    have same := (p.work 512 (by decide) (by decide)).keep 0x4bbb68
      (by unfold Protected; right; decide +kernel)
    rw [same,par.keep _ (by decide) (by decide),zero]
    rfl
  obtain ⟨_,_,_,_,tip,_⟩ := p.trace
  have draw : firstDraw.drawn = cell firstDraw.child (initialCount firstDraw.child) := rfl
  have partner : firstDraw.partner 0 = 0x4bbb50 := by decide +kernel
  rw [Draw.equal,draw,partner,tip.append.label,old]

theorem first_join (r : Loaded m h seed ra sp s) :
    ∃ t z, Visit m h s s t z initialCount firstDraw 90 72 1 ∧
      Finished m h s s z initialCount (post initialCount firstDraw 1) firstDraw 162 1 1 ∧
      Runs m h s z 162 456 2 ∧ Inventory s z (post initialCount firstDraw 1) ∧
      ∀ q, Retained.Bank q → z.getMem q = s.getMem q := by
  have ask := first_ask r
  have inv := initial r
  obtain ⟨t,x,p⟩ := (ask.pick (by decide) inv r).resolve_left (fun full => absurd full.1 (by decide))
  have eq := first_equal p r
  obtain ⟨_,_,_,_,_,price⟩ := p.trace
  have px : x = 90 := price
  subst x
  obtain ⟨z,y,b,v⟩ := p.visit ask (by decide) inv r
  have one : b = 1 := (v.result.resolve_left (fun miss => miss.2.1.skipped 0 (by decide) eq)).1
  subst b
  obtain ⟨_,i,_,_,cost,_,out⟩ := v.search.result.resolve_left (fun miss => by have := miss.1; omega)
  have hi : i < 1 := out.choice.lt
  have z0 : i = 0 := by omega
  subst i
  have py : y = 72 := cost
  subst y
  have done := v.finish ask
  obtain ⟨run,heap,marks,_⟩ := done.bound ask
  exact ⟨t,z,v,done,run,heap,marks⟩

#print axioms first_ask
#print axioms first_equal
#print axioms first_join
end Alias29.U2752.HT3.Launch.Group.Lazy
