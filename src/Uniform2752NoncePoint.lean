import Uniform2752DigestCensus
import Uniform2752FinalPPoint2752
import Uniform2754DrawPLaw

/-! Place identity for the installed point. See NonceRun2752.md. -/
namespace Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

def rectIndex (i : Alias29.U2754.MapP.Input 197) : Fin 312698880 :=
  finProdFinEquiv (finProdFinEquiv ((⟨i.2.2.val % 29,Nat.mod_lt _ (by decide)⟩ : Fin 29),
    i.2.1),i.1)

theorem rectIndex_eq (i : Alias29.U2754.MapP.Input 197) :
    rectIndex i = (Alias29.U2754.MapP.flatten 197 i).1 := by
  apply Fin.ext
  simp only [rectIndex,finProdFinEquiv_apply_val,Alias29.U2754.MapP.flatten]
  omega

theorem acceptedPlace (a : BitVec 256) (h : Digest.good a) :
    (Alias29.U2754.DigestP.layout point2752 ⟨a.toFin,h⟩).1 =
      (Digest.layout ⟨a,h⟩).1.1 := by
  let i := Alias29.U2754.DigestP.joined point2752
    (Alias29.U2754.DigestP.permute point2752
      (Alias29.U2754.DigestP.fields point2752
        (Alias29.U2754.DigestP.accepted point2752 ⟨a.toFin,h⟩))).2.2.1
  have eq := congrArg (fun r : Fin 312698880 => Alias29.point r.val) (rectIndex_eq i).symm
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_)))
  · exact congrArg Prod.fst eq
  · exact congrArg (fun t => t.2.1) eq

theorem pickedPlace {t : Digest.Mark} {a : BitVec 256} {p : Digest.Place}
    (hit : Digest.pick t a = some p) :
    (Short2755.Primary.RootGame.Alias29.Draw2754P.read point2752 a.toFin).1 = p := by
  unfold Digest.pick at hit
  split at hit
  · rename_i h
    dsimp only at hit
    split at hit
    · have good : Alias29.U2754.DigestP.good point2752
          (Alias29.U2754.DigestP.limbs a.toFin) := h
      rw [Short2755.Primary.RootGame.Alias29.Draw2754P.read,dif_pos good]
      exact (acceptedPlace a h).trans (Option.some.inj hit)
    · contradiction
  · contradiction

#print axioms rectIndex_eq
#print axioms acceptedPlace
#print axioms pickedPlace
end
end Uniform2752.Reader.PM
