import Uniform2752NonceIsolatedClear

/-! Start the owner search at the given place and carry. See NonceIsolatedStart2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Place)
open Isolated
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

theorem isolatedStart (p : Place) (y : ℕ) (hy : y < 2^64)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    ∃ S b : MachineState,
      SearchStart (Attached.Route.height p) S b ∧ OfferAt p b ∧
      (b.getMem 0x18f0).toNat = y ∧ LogCap.HasCounts b ∧
      FreshCounters b ∧
      Stores.Owner.LogRows.JoinHeaders.Installed (Attached.Route.height p) b ∧
      Stores.Menu.High (initialState legacy2752 .sign input) b ∧
      (∀ a : Word, 0x44000 ≤ a.toNat → a.toNat < 0x48000 → b.getMem a = 0) ∧
      b.getMem 5120 = 0 := by
  obtain ⟨c,hc⟩ := countBank
  let v := initialState legacy2752 .sign input
  let s := reset c v p y
  let n := (Attached.Route.height p).value.toNat
  obtain ⟨b,_,start,copy,_,fresh,headers,_⟩ :=
    seekHeaders (d := Attached.Route.height p) (fun _ => 0)
      (Isolated.parameters c p y input) (Isolated.clear c v p y)
  have offer := Isolated.fields c v p y
  refine ⟨s,b,start,⟨?_,?_⟩,?_,?_,fresh,headers,?_,?_,?_⟩
  · rw [start.ready.fields 4328 (by decide) (by decide)]
    exact offer.tag
  · rw [start.ready.fields 4320 (by decide) (by decide)]
    exact offer.pos
  · rw [start.ready.saved 0x18f0 (by decide) (by decide) (by decide)]
    exact Isolated.carry c v p y hy
  · apply allCounts.preserve (Isolated.counts c v p y hc)
    intro x hx
    exact start.storage x (.inl (.inl (.inl ⟨hx.bounds.1,by have := hx.bounds.2; omega⟩)))
  · intro x hx
    exact (start.ready.retry x (.inr hx)).trans (Isolated.high c v p y x hx)
  · intro x lo hi
    exact (copy.labels x lo hi).trans (clean c v p y n x (.inr (.inl ⟨lo,hi⟩)))
  · exact (start.ready.fields 5120 (by decide) (by decide)).trans (show s.getMem 5120 = 0 from rfl)

#print axioms isolatedStart
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
