import Uniform2754ChainThreeCatalog
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


namespace Project


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired


open Coins CarrierEvent CarrierEncode.OwnerCode



variable {d a : ℕ}


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix




/-- The largest multiplicity after retaining site and suffix bits. -/
def peak (d : ℕ) (S : Finset Seed) :=
  (univ : Finset (Density.Key d)).sup (fun z => (Density.fiber S z).card)

def exactRate (d : ℕ) (S : Finset Seed) := (peak d S : ℚ) / 2^d

variable {S : Finset Seed} {R : ℚ}

theorem rateBound (d : ℕ) (S : Finset Seed) : Density.bounded d S (exactRate d S) := by
  intro z
  rw [exactRate,div_mul_cancel₀ _ (by positivity)]
  exact Nat.cast_le.mpr (le_sup (f:=fun y => (Density.fiber S y).card) (mem_univ z))

theorem rateLeast (h : Density.bounded d S R) : exactRate d S ≤ R := by
  rw [exactRate,div_le_iff₀ (by positivity)]
  obtain ⟨z,_,eq⟩ := exists_mem_eq_sup (univ : Finset (Density.Key d))
    univ_nonempty (fun y => (Density.fiber S y).card)
  rw [peak,eq]
  exact h z

theorem rateEmpty (d : ℕ) : exactRate d ∅ = 0 := by
  simp [exactRate,peak,Density.fiber]

#print axioms rateBound
#print axioms rateLeast
#print axioms rateEmpty

def resize (d : ℕ) (S : Finset Seed) (c : Coins.Account) :=
  if c.hot then Account.ordinary (.center (exactRate d S * 2^46))
  else if S = ∅ then Account.ordinary .fresh else c

theorem resizeHot (d : ℕ) (S : Finset Seed) (c : Coins.Account) :
    (resize d S c).hot = c.hot := by
  unfold resize
  split
  next e => exact e.symm
  next e =>
    split
    · exact (Bool.eq_false_iff.mpr e).symm
    rfl

theorem resizeReady (hd : d ≤ 44) {c : Coins.Account} {w : Contacts.Path}
    (h : Account.ready w d S c) : Account.ready w d S (resize d S c) := by
  unfold resize
  split
  next e =>
    have all : ∀ x ∈ S, (play x).site d = w.site d := by
      have q := h S (Subset.refl _)
      cases c with
      | marked => cases e
      | ordinary c =>
        cases c with
        | center M => exact q.2
        | _ => cases e
    intro U sub
    have sp := sparseOfBound hd (by unfold exactRate; positivity) (rateBound d S)
      (fun x hx y hy => (all x hx).trans (all y hy).symm)
    exact ⟨sparseMono play sp sub le_rfl,fun x hx => all x (sub hx)⟩
  split
  · intro U sub;trivial
  exact h


def Pool.tighten (P : Pool n) (d : ℕ) : Pool n where
  seeds := P.seeds
  hot := P.hot
  codes := P.codes
  initial t i := resize d (P.seeds t i) (P.initial t i)
  density t i := exactRate d (P.seeds t i)

theorem Pool.tightValid (P : Pool n) (hd : d ≤ 44) (h : P.valid d) :
    (P.tighten d).valid d := by
  refine ⟨⟨h.1.1,h.1.2,fun u t i => resizeReady hd (h.1.3 u t i),
    fun u t i => (resizeHot ..).trans (h.1.4 u t i)⟩,?_⟩
  exact fun t => ⟨fun i => by simp only [tighten,exactRate];positivity,fun i _ => rateBound d _⟩

variable {i : Fin 25} {hj : j.val ≤ 27}

def Book.tighten (B : Book i j k hj s) : Book i j k hj s :=
  { B with
    p := fun a l => (B.p a l).tighten (alignedStart j)
    cover := B.cover
    valid := fun a l => (B.p a l).tightValid (safeCut hj) (B.valid a l) }

theorem Book.tightPaid (B : Book i j k hj s) :
    projectedPrice i j k hj s ≤ B.tighten.price := B.tighten.paid

#print axioms resizeReady
#print axioms Pool.tightValid
#print axioms Book.tightPaid

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
