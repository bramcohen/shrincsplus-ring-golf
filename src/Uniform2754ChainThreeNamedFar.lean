import Uniform2754ChainThreeAtoms
import Uniform2754ChainRepairPhysicalNear
import Alias29PinLag
import Alias29PinFlexFresh

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **WordSupply**, the `far` input of
`Uniform2754ChainThreeNamedB`: the named roles are not `near` at `b+4`
(`docs/reduction/ThreeGridSecond.md`, "A second-word exclusion": "Thus near at b+4 is false").

The paper argues by intervals of relative differences. Main already has the geometric facts in
another form, so this proof uses them directly.
* `markLater`: if `a` is marked at date `i` with grade `j ≤ 8` (`markAt a w i j x`), every later site
  in the sense of `laterSite` has `t ≤ i+1+j` or `i+10 ≤ t`. This holds for any offset,
  including the edge `x = size j` of the near role. Aliases use `returnAlias`, later markers use
  `nestedCone`, `coexist` and `laterMarker`, and `t = 44` is direct.
* `notNear`: with `j ≤ 3`, the label is not `near` at `i+5`. An alias would need
  `i+5 ≤ t < i+9`. A now visit in block `i+5` lands its marker at
  `date+1+grade' ≤ i+9`, with `grade'` the grade or one more (`Visit.stamp`, `Visit.now`).
* `Holds.farNot`, `Holds.middleNot`, `Holds.nearNot`: `initial` (Carrier) marks the three
  roles at date `j` with grades `far s`, `1` and `near s`, all at most one. Hence on every
  `Holds` term no role path is `near` at `j+5 = b+4` against the target `Event.path k r`.
  For the aligned cells (`j ≡ 3 mod 4`, `b = j+1`) this is the `far` hypothesis of
  `NamedB.namedLe` with `s = b`.

No hypotheses beyond `Holds`. Applying NamedB also needs the carrier lanes and paths of the
named labels, which is the link from `Holds` labels to the carrier leg. That link is not here.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry

variable {a w : Path} {i j t : ℕ} {x : ℤ}

/-- After a mark at `i` with grade `j`, a later site lands by `i+1+j` or from `i+10` on. -/
theorem markLater (m : markAt a w i j x) (l : j ≤ 8) (r : Flex.laterSite a w i t) :
    t ≤ i+1+j ∨ i+10 ≤ t := by
  rcases r with ⟨lt,e⟩|⟨k,h,y,lt,rfl,sz,v⟩|⟨rfl,h⟩
  · rw [show t = i+1+(t-(i+1)) by omega] at e
    rcases returnAlias m l e with ⟨q,_⟩|⟨q,_⟩ <;> omega
  · rw [show k = i+1+(k-(i+1)) by omega] at v
    obtain ⟨z,d,e,c⟩ := nestedCone v sz
    have co := coexist (a:=a) (i:=i+1) m.2.2 c
    rcases laterMarker l m.1 m.2.1 d e co with ⟨q,_⟩|⟨q,_⟩ <;> omega
  · omega

end Short2755.Primary.RootGame.Alias29.Reentry.Partial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section

namespace Coins.Account.NamedFar
open Wide.Repair.Hybrid

/-- A label marked at `i` with grade at most three is not `near` at `i+5`. -/
theorem notNear {a w : Contacts.Path} {i j : ℕ} {x : ℤ} (m : markAt a w i j x) (l : j ≤ 3) :
    ¬ near a w (i+5) := by
  rintro (⟨t,lo,hi,h⟩|⟨v,e,z,hv⟩)
  · have r : laterSite a w i t := Or.inl ⟨by omega,usedAlias _ _ h⟩
    have := Partial.markLater m (by omega) r
    omega
  · obtain ⟨l',sm,g,y,sz,mk⟩ := Visit.stamp hv
    have r : laterSite a w i (v.date+1+l') :=
      Or.inr (Or.inl ⟨v.date,l',y,by unfold Visit.date; omega,rfl,sz,mk⟩)
    have h := Partial.markLater m (by omega) r
    have hs := v.slot.isLt
    unfold Visit.now at z
    unfold Visit.date at h
    omega

end Coins.Account.NamedFar
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant
variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}
namespace Project
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket} {b : Bucket (n+1)} {p : Atom n}

theorem Holds.farNot (h : Holds j s hj g k r b p) :
    ¬ Coins.Account.near (Event.path k (b (g 0).succ)) (Event.path k r) (j.val+5) :=
  Coins.Account.NamedFar.notNear (j:=Ordinary2754.Triple.far s) h.2.2.1.2.1
    (by unfold Ordinary2754.Triple.far; split <;> omega)

theorem Holds.middleNot (h : Holds j s hj g k r b p) :
    ¬ Coins.Account.near (Event.path k (b (g 1).succ)) (Event.path k r) (j.val+5) :=
  Coins.Account.NamedFar.notNear (j:=1) h.2.2.1.2.2.1 (by decide)

theorem Holds.nearNot (h : Holds j s hj g k r b p) :
    ¬ Coins.Account.near (Event.path k (b (g 2).succ)) (Event.path k r) (j.val+5) :=
  Coins.Account.NamedFar.notNear (j:=Ordinary2754.Triple.near s) h.2.2.1.2.2.2
    (by unfold Ordinary2754.Triple.near; split <;> omega)

/-- All three named roles. -/
theorem Holds.rolesNot (h : Holds j s hj g k r b p) (i : Fin 3) :
    ¬ Coins.Account.near (Event.path k (b (g i).succ)) (Event.path k r) (j.val+5) := by
  fin_cases i
  · exact h.farNot
  · exact h.middleNot
  · exact h.nearNot

end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three

open Short2755.Primary.RootGame.Alias29.Reentry
#print axioms Partial.markLater
#print axioms Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.NamedFar.notNear
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.Holds.farNot
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.Holds.middleNot
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.Holds.nearNot
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.Holds.rolesNot
