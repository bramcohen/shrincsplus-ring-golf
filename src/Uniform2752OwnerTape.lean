import Uniform2752OwnerRow2
import Uniform2752OwnerStops

/-! Statement and proofs; built by the lead before landing.

`OwnerLink2.stops_cover` from the row's tape (CandidateObligations: the identification of the layer-0 row with the
model's refusal list).

Let `r0 : FreshRetry.Row Ω 0` and `g : Ω → Space a` (the transport of `OwnerLink2`). Named row-side requirements:
* `hwide`: the policy of every prefix never widens (`wide = false`), so it is its own `Policy.signer`
  (`signer_self`, proved here);
* `hreq`: it requests the constant carry `t` (`(request n k s).val = t`), as `lost_eq_exhausted` needs;
* `hcap`: `a.cap = (data 0).offers` (the root cap of the searched tree is the number of offers; both are 722181);
* `htape`: on a good sample the word the row reads at the `i`-th address of its prefix, as a bit vector, is the model's
  answer at the `i`-th input of `lst` (this packs the two split equivalences `Fin size ≃ Node × Node` of the address and
  `Raw ≃ Ans`, `BitVec.ofFin`, into one equation on the reads).
From these `stops_cover_of_tape` proves the `stops_cover` field using `exhausted_eq_lost` (list induction over the
tape, `Uniform2752OwnerStops`) and `signer_hdec` (the per-answer decision against `gate` and `offer`). Nothing about
`pres` or `short_iff` is touched: `ownerLink2_of_tape` only fills the `stops_cover` field of an `OwnerLink2`.

Joint satisfiability: `hwide`, `hreq` hold for the policy built in `exists_policy` (`Uniform2752OwnerStops`) at any
`t < 54398`; `hcap` is a numeral equation between two constants of the layer-0 data; `htape` is satisfiable by choosing
the address of each prefix to enumerate `lst` in order and `split` so that its table reads the sample's answers. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
open OracleComp OracleSpec FieldTree FieldTree.Sr FieldTree.Sr.Signer
open scoped Classical

theorem signer_self {S : Type} (p : Uniform2752.CarryPath.Policy 0 S)
    (h : ∀ n k s, p.wide n k s = false) : p.signer = p := by
  cases p with
  | mk request wide next =>
    simp only [Uniform2752.CarryPath.Policy.signer]
    congr 1
    funext n k s
    exact (h n k s).symm

theorem stops_cover_of_tape {Ω : Type} [Fintype Ω]
    (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp} (g : Ω → Space a) (t : ℕ)
    (hcap : a.cap = (Uniform2752.CountScreen.data 0).offers)
    (hwide : ∀ pre n k s, (r0.policy pre).wide n k s = false)
    (hreq : ∀ pre n k s, ((r0.policy pre).request n k s).val = t)
    (htape : ∀ ω (hg : Goodn Alias29.Shortage.merkleNodeOf rsd a (g ω).1)
      (i : Fin (Uniform2752.CountScreen.data 0).offers),
      BitVec.ofFin ((r0.split ω).2 (r0.address (r0.split ω).1 i)) =
        (g ω).2 ((lst Alias29.Shortage.merkleNodeOf rsd a (g ω).1).get
          (i.cast ((Goodn.len Alias29.Shortage.merkleNodeOf rsd hg).trans hcap).symm))) :
    ∀ ω, Goodn Alias29.Shortage.merkleNodeOf rsd a (g ω).1 →
      lost (gate (layer 4) t screenedRanks) (offer 4 t) (g ω).2
        (lst Alias29.Shortage.merkleNodeOf rsd a (g ω).1) 14 = true → r0.stops ω := by
  intro ω hg hl
  have hL : (lst Alias29.Shortage.merkleNodeOf rsd a (g ω).1).length =
      (Uniform2752.CountScreen.data 0).offers :=
    (Goodn.len Alias29.Shortage.merkleNodeOf rsd hg).trans hcap
  have hs := signer_self (r0.policy (r0.split ω).1) (hwide (r0.split ω).1)
  have key := exhausted_eq_lost (r0.policy (r0.split ω).1).signer.step
    (gate (layer 4) t screenedRanks) (offer 4 t) (g ω).2
    (signer_hdec (r0.policy (r0.split ω).1) t (hreq (r0.split ω).1))
    (Uniform2752.CountScreen.data 0).offers
    (lst Alias29.Shortage.merkleNodeOf rsd a (g ω).1) hL
    (fun i => BitVec.ofFin ((r0.split ω).2 (r0.address (r0.split ω).1 i)))
    (fun i => htape ω hg i) 14
    (r0.init (r0.split ω).1 fun j => (r0.split ω).2 j.val)
  rw [hs] at key
  unfold Uniform2752.FreshRetry.Row.stops
  exact key.trans hl

/-- An `OwnerLink2` from the transport, the two probability facts and the row's tape. -/
def ownerLink2_of_tape {Ω : Type} [Fintype Ω]
    (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp} (g : Ω → Space a) (t : ℕ)
    (pres : pr (fun ω : Ω => ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a (g ω).1) ≤
      pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a =>
        ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a o))
    (short_iff : ∀ ω, r0.short ω ↔ ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a (g ω).1)
    (hcap : a.cap = (Uniform2752.CountScreen.data 0).offers)
    (hwide : ∀ pre n k s, (r0.policy pre).wide n k s = false)
    (hreq : ∀ pre n k s, ((r0.policy pre).request n k s).val = t)
    (htape : ∀ ω (hg : Goodn Alias29.Shortage.merkleNodeOf rsd a (g ω).1)
      (i : Fin (Uniform2752.CountScreen.data 0).offers),
      BitVec.ofFin ((r0.split ω).2 (r0.address (r0.split ω).1 i)) =
        (g ω).2 ((lst Alias29.Shortage.merkleNodeOf rsd a (g ω).1).get
          (i.cast ((Goodn.len Alias29.Shortage.merkleNodeOf rsd hg).trans hcap).symm))) :
    OwnerLink2 r0 a t screenedRanks where
  g := g
  pres := pres
  short_iff := short_iff
  stops_cover := stops_cover_of_tape r0 g t hcap hwide hreq htape

#print axioms signer_self
#print axioms stops_cover_of_tape
#print axioms ownerLink2_of_tape
end
end Alias29.Shortage.Keys.Family
