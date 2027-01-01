import Uniform2752SecurityImages2752

/-!
# Entry 31 (`1.1.1.9`): `InstalledRows`

Constructs `RowsPremise D Ut Us Ub Uo` via the 4-decision graph over
`avgKeys nu (Experiment.original D)` (from `ReaderAssembly2752.md` §3 and
`ReaderRowsPremiseAudit2752.md`).
-/

set_option autoImplicit false

open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Short2755.Primary.RootGame.FitsCert (Tail Branch P)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Uniform2752.Reuse.Mask
open OracleComp

noncomputable def Ready2752.InstalledRows.checked
    (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D)) :
    RowsPremise D Ut Us Ub Uo :=
  let B₀ := (Fin 412 → Prop) × (Tail → Prop) × (Branch → Prop) × (P → Prop)
  let record : RawTable × Experiment.Seed D → B₀ := fun k =>
    (fun t => (Ut k.1 k.2.1).W t k.2.2,
     fun s => (Us k.1 k.2.1).W s k.2.2,
     fun b => (Ub k.1 k.2.1).W b k.2.2,
     fun p => (Uo k.1 k.2.1).W p k.2.2)
  let K := avgKeys nu (Experiment.original D)
  { B₀ := B₀
    record := record
    bt := fun v => v.1
    bs := fun v => v.2.1
    bb := fun v => v.2.2.1
    bo := fun v => v.2.2.2
    rec_top := fun _ _ _ _ => Iff.rfl
    rec_suffix := fun _ _ _ _ => Iff.rfl
    rec_branch := fun _ _ _ _ => Iff.rfl
    rec_owner := fun _ _ _ _ => Iff.rfl
    B := B₀
    keep := id
    joint := (fun k => (k, record k)) <$> K
    joint_fst := by
      rw [← LawfulFunctor.comp_map]
      exact LawfulFunctor.id_map _
    rec_keep := by
      intro z hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨k, _, rfl⟩ := hz
      rfl }

#print axioms Ready2752.InstalledRows.checked
