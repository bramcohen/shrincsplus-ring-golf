import Uniform2752SecurityImages2752

/-!
# `RowsPremise` holds for every choice of rows (vacuity check)

`RowsPremise Dm Ut Us Ub Uo` (UpperLaw §5.1) is inhabited for **arbitrary** rows: take the record to be
the key itself, the decision predicates to evaluate the rows, `B` the key type, `keep = id` and `joint`
the diagonal of the key law. So the structure as stated constrains nothing; the paper content of R5
(the record is the exposed B0 after extraction, not the whole key) is not captured by its fields.
-/
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 40000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open OracleComp OracleSpec OracleComp.EvalDist

/-- Any four rows satisfy `RowsPremise`. -/
noncomputable def rowsPremise_any (Dm : Finset ShrincsGolf.Query)
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)) :
    RowsPremise Dm Ut Us Ub Uo where
  B₀ := _root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm
  record := id
  bt z t := (Ut z.1 z.2.1).W t z.2.2
  bs z s := (Us z.1 z.2.1).W s z.2.2
  bb z b := (Ub z.1 z.2.1).W b z.2.2
  bo z p := (Uo z.1 z.2.1).W p z.2.2
  rec_top _ _ _ _ := Iff.rfl
  rec_suffix _ _ _ _ := Iff.rfl
  rec_branch _ _ _ _ := Iff.rfl
  rec_owner _ _ _ _ := Iff.rfl
  B := _root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm
  keep := id
  joint := (fun k => (k, k)) <$>
    _root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)
  joint_fst := by rw [Functor.map_map]; exact id_map _
  rec_keep z hz := by
    rw [support_map] at hz
    obtain ⟨k, _, rfl⟩ := hz
    rfl

end Short2755.Primary.RootGame.Alias29.External.Strong2754P
