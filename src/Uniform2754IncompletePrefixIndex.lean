import Uniform2754IncompletePrefixEvent
import Uniform2754IncompletePrefixRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Forest
variable {A : Row (j.val+1)}

def Indexed (A : Row (j.val+1)) (k : Fin 3) (q L c : ℕ) :=
  ∃ level : Fin (A.forest L c).length → ℕ,
    (∀ b, 1 ≤ b → b ≤ Secondary.height (j.val+1) L →
      (group q (j.val+1) L c b).Nonempty → ∃ i, level i = b) ∧
    ∀ i, PrefixCover A k ((A.forest L c).get i)
      (2 * ((A.primary L c).mass A.moment q c : ℚ))
      (fun z : Bucket q × Ticket => occurs j k L c (level i) z)

theorem prefixRows (pos : 0 < L)
    (small : A.explicitForest L = true → ∀ c, 2 ≤ c → c ≤ q → Indexed (j:=j) A k q L c)
    (large : A.explicitForest L = false →
      PrefixCover A k (A.tilt L) (2 * ((premium A.moment q 0 (A.tiltPrice L) * A.area L : ℚ≥0) : ℚ))
        (fun z : Bucket q × Ticket => ∃ w, runAt j k L w z)) :
    PrefixRows (j:=j) A k q L := by
  refine ⟨?_,large⟩
  intro eq c lo hi
  obtain ⟨level,get,bills⟩ := small eq c lo hi
  refine ⟨fun i => occurs j k L c (level i),?_,bills⟩
  intro z hz
  obtain ⟨b,l,h,e⟩ := occursOfSize pos (A.short _ eq) hz
  obtain ⟨w,r,s,m,p⟩ := e
  obtain ⟨i,he⟩ := get b l h ⟨s,m⟩
  subst b
  exact ⟨i,w,r,s,m,p⟩

#print axioms prefixRows
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
