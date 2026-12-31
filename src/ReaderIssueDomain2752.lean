import HonestOracleEager
import Uniform2754FinalGame21
import Uniform2754ImagesDomain

/-! One finite table for the security transfer in ReaderTop2752 §1.
Use the joint loss and sign computation as `joint`. The caller can add
the service footprint before any secret or hash assignment is drawn. -/
namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp Alias29.Contest Alias29.U2754.Images
open Short2755.Primary.RootGame.Alias29.External.InstallGame (domain)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000

/-- All one-block sites, including the coefficient requests, remain covered
when the signing and service footprints enlarge the game domain. -/
theorem exists_issue_domain (s : Submission) (adv : Adversary s.sizes)
    (lost : SecretKey → OracleComp HashSpec Bool)
    {α : Type} (joint : SecretKey → Message → OracleComp HashSpec α)
    (extra : Finset Query) :
    ∃ D : Finset Query, extra ⊆ D ∧ Bank.book ⊆ D ∧
      domain (machinePrograms s) adv ⊆ D ∧
      (∀ seed a, request seed a ∈ D) ∧
      (∀ sk, footprint (liftM (lost sk) : OracleComp World Bool) ⊆ D) ∧
      (∀ sk m, footprint (liftM (joint sk m) : OracleComp World α) ⊆ D) := by
  let loss (sk : SecretKey) := footprint (liftM (lost sk) : OracleComp World Bool)
  let both (sk : SecretKey) (m : Message) :=
    footprint (liftM (joint sk m) : OracleComp World α)
  let queries (sk : SecretKey) := loss sk ∪ univ.biUnion (both sk)
  let D := (extra ∪ Bank.book) ∪
    (domain (machinePrograms s) adv ∪ univ.biUnion queries)
  have book : Bank.book ⊆ D := subset_union_right.trans subset_union_left
  have sub (sk : SecretKey) : queries sk ⊆ D :=
    (subset_biUnion_of_mem queries (mem_univ sk)).trans
      (subset_union_right.trans subset_union_right)
  refine ⟨D, subset_union_left.trans subset_union_left, book,
    subset_union_left.trans subset_union_right, fun _ _ => book (Bank.included rfl),
    fun sk => subset_union_left.trans (sub sk), ?_⟩
  intro sk m
  exact (subset_biUnion_of_mem (both sk) (mem_univ m)).trans
    (subset_union_right.trans (sub sk))

#print axioms exists_issue_domain
end Uniform2752.Machine
