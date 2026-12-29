import SignHeadSources
import SignHT3Blanks

/-! The saved HT3 records and quotient words determine all the
fixed inputs at the top layer of the signer's selected walk. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.U2752.Top (Top2752)
open PathWire (Prior)
open HT3.Opening (AtHT2 Roots Cache High attached_fields attached_keep)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {tree old d s entry u : MachineState} {p : Place} {pr : Prior p d s}
  {a : BitVec 256} {n b : Nat} {q : Hash} {S : OpenScan} {t : Top2752 S.toScan} {o : Opened}

/-- Only the three lower leaf nonces and their first siblings are
left to bound. These are read at the actual lower handoffs. -/
structure LowerInputs (pr : Prior p d s) : Prop where
  nonce : ∀ i : Fin 4, i.val < 3 → (nonces pr i).toNat < Wire.leafNonceR i
  first : ∀ i : Fin 4, i.val < 3 → labels pr i < 131 * 2^width i

theorem pad_range {x : Word} (hx : x ∈ pads) :
    0x70010 ≤ x.toNat ∧ x.toNat < 0x70d80 := by
  simp only [pads,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Blank.initial (input : ShrincsGolf.Input images2752.sizes .sign) :
    Blank (initialState images2752 .sign input) := by
  intro x hx
  obtain ⟨lo,hi⟩ := pad_range hx
  have base : dataBase (images2752.image .sign) = 0xff6000 := base_eq
  have len : (images2752.image .sign).data.length = 40960 := data_length
  exact initialState_sign_getMem_zero images2752 input x rfl rfl (by omega)
    (by rw [base]; omega) (by rw [base,len]; decide)

theorem Blank.transfer (z : Blank tree) (frame : ∀ x : Word,
    0x70010 ≤ x.toNat → x.toNat < 0x70d80 → old.getMem x = tree.getMem x) : Blank old := by
  intro x hx
  obtain ⟨lo,hi⟩ := pad_range hx
  exact (frame x lo hi).trans (z x hx)

theorem Blank.decoded (z : Blank tree) (frame : High tree old)
    (hit : AttachedEntry entry q old d n b a p) : Blank d := by
  intro x hx
  have lo := (pad_range hx).1
  exact (attached_fields hit x lo).trans ((frame.fields x (by omega)).trans (z x hx))

theorem LowerInputs.opened (h : LowerInputs pr) (z : Blank d)
    (r : AtHT2 d u S t p o) : Inputs pr := by
  obtain ⟨nonce,opp,_⟩ := r.fixed
  rw [r.out.leafNonce] at nonce
  rw [r.out.oppositeLo,r.out.oppositeHi] at opp
  refine ⟨z,opp,?_,?_⟩
  · exact four (h.nonce 0 (by decide)) (h.nonce 1 (by decide)) (h.nonce 2 (by decide)) nonce
  · refine four (h.first 0 (by decide)) (h.first 1 (by decide)) (h.first 2 (by decide)) ?_
    change HT3.label d p.2.2.2.val < 131 * 2^120
    rw [r.opened.label]
    exact r.opened.head.2.bound

/-- Read the selected opening on the walk itself. In particular the
HT2 state is the one used by its first lower call. -/
theorem selected (pr : Prior p d s) (roots : Roots tree (S.chosen t.out))
    (cache : Cache tree old (S.pair t.out))
    (hit : AttachedEntry entry q old d n b a p) :
    ∃ o, AtHT2 d pr.call2 S t p o := by
  have data := cache.keep (attached_keep hit)
  obtain ⟨o,h⟩ := (roots.copied data.data).opened p
  exact ⟨o,h.at_ht2 hit.coords data.stored pr.table pr.top pr.frame⟩

theorem LowerInputs.saved (h : LowerInputs pr) (roots : Roots tree (S.chosen t.out))
    (cache : Cache tree old (S.pair t.out)) (frame : High tree old)
    (z : Blank tree) (hit : AttachedEntry entry q old d n b a p) : Inputs pr := by
  obtain ⟨o,r⟩ := selected pr roots cache hit
  exact h.opened (z.decoded frame hit) r

#print axioms Blank.initial
#print axioms Blank.transfer
#print axioms Blank.decoded
#print axioms LowerInputs.opened
#print axioms selected
#print axioms LowerInputs.saved
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
