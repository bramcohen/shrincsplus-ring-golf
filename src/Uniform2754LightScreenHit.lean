import Uniform2754LightScreenFail

/-! UNTESTED. When the opening is some.

`opening d r T m = some (x,y)` exactly when the walk chooses the salt `x` and the digest table answers `y` at `(x,m)` (`opening_some_iff`). A chosen salt always has an answer
(`opening_of_chosen`, from `ewalk_some`), so `opening` is some iff `chosen` is some (`opening_isSome_iff`), and then the pair is the chosen salt with the table answer (`opening_eq_of_chosen`).
This is the `win` side of `onPath_stateless` and the complement of `opening_none_iff`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section

/-- UNTESTED. The opening is some exactly for the chosen salt with the table answer. -/
theorem opening_some_iff (d : Dig) (r : Starts) (T : DigTab) (m : Message) (x : Salt) (y : Answer) :
    opening d r T m = some (x,y) ↔ chosen d r T m = some x ∧ T (x,m) = some y := by
  unfold opening
  rcases hc : chosen d r T m with _ | z
  · simp
  · simp only [Option.bind_some, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨w,hw,hz,hy⟩
      subst hz; subst hy
      exact ⟨rfl,hw⟩
    · rintro ⟨hz,hy⟩
      cases hz
      exact ⟨y,hy,rfl,rfl⟩

/-- UNTESTED. A chosen salt has a table answer, so the opening is some. -/
theorem opening_of_chosen (d : Dig) (r : Starts) (T : DigTab) (m : Message) (x : Salt)
    (hx : chosen d r T m = some x) : ∃ y, opening d r T m = some (x,y) := by
  obtain ⟨y,hy⟩ := ewalk_some d m (r m) T d.T 0 _ (x := x) hx
  exact ⟨y,(opening_some_iff d r T m x y).mpr ⟨hx,hy⟩⟩

/-- UNTESTED. The opening is some exactly when the walk chooses a salt. -/
theorem opening_isSome_iff (d : Dig) (r : Starts) (T : DigTab) (m : Message) :
    (opening d r T m).isSome = true ↔ (chosen d r T m).isSome = true := by
  constructor
  · intro h
    by_contra hn
    have : chosen d r T m = none := by simpa using hn
    rw [(opening_none_iff d r T m).mpr this] at h
    simp at h
  · intro h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨y,hy⟩ := opening_of_chosen d r T m x hx
    rw [hy]; rfl

/-- UNTESTED. With a chosen salt the opening is that salt with the table answer. -/
theorem opening_eq_of_chosen (d : Dig) (r : Starts) (T : DigTab) (m : Message) (x : Salt)
    (hx : chosen d r T m = some x) :
    opening d r T m = (T (x,m)).map (fun y => (x,y)) := by
  unfold opening
  rw [hx]; rfl

#print axioms opening_some_iff
#print axioms opening_of_chosen
#print axioms opening_isSome_iff
end
end Short2755.Primary.RootGame.Alias29.External.Projection
