import Uniform2754PairedLowJoined
import Uniform2754PairedLowCacheEq
import Alias29PairedShareEq
import Alias29ContactsPairTapeCompose
namespace Alias29.PairLite.Tape.P1
open FastRows Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

theorem validCode (j : ℕ) (h : j<9) : within (size j) (tag j) ∧
    liftTag (size j) (tag j)=tag j ∧ classCode (size j) (tag j)=j := by
  unfold within
  interval_cases j <;> decide

theorem joinedStepEq (u b q D : ℕ) (B : Rates) :
    joinedStep u b q D B = step registered u b q D B := by
  rw [joinedStep,memoEq]
  funext w f k x y z
  simp only [step]
  split
  · rfl
  split
  · rename_i a
    rcases a with ⟨hx,hy,hz,hq⟩
    obtain ⟨sx,tx,cx⟩ := validCode x hx
    obtain ⟨sy,ty,cy⟩ := validCode y hy
    obtain ⟨sz,tz,cz⟩ := validCode z hz
    let v : Window := ⟨k,size x,size y,size z,tag x,tag y,tag z⟩
    have pv : promote v=v := by simp only [v,promote,tx,ty,tz]
    have hv : validState v q := ⟨sx,sy,sz,hq⟩
    rw [joinedEq registered registered_ok]
    simpa only [v,cx,cy,cz] using bundleEq registered B u b q D f v hv pv
  rfl
#print axioms joinedStepEq
end Alias29.PairLite.Tape.P1
