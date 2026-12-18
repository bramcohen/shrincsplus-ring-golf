import Uniform2754PairedLowLayer
namespace Alias29.PairLite.Tape.P1
open FastRows Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

theorem composeBound (u b q D f k x y z : ℕ) (B : Rates) (U : ℕ → ℕ)
    (a : x<9 ∧ y<9 ∧ z<9 ∧ k+size x+size y+size z ≤ q)
    (p : ∀ d, D ≤ d → d≤q-k-size x → tailCost registered u b B f k d ≤ U d) :
    price registered u b q D B f k x y z ≤ compose u b D (q-k-size x) y z
      (fun d => charge registered u b B false false f k x (clipped (q-k-size x) d y) d) U := by
  rcases a with ⟨hx,hy,hz,hq⟩
  obtain ⟨sx,tx,cx⟩ := validCode x hx
  obtain ⟨sy,ty,cy⟩ := validCode y hy
  obtain ⟨sz,tz,cz⟩ := validCode z hz
  let v : Window := ⟨k,size x,size y,size z,tag x,tag y,tag z⟩
  have pv : promote v=v := by simp only [v,promote,tx,ty,tz]
  have hv : validState v q := ⟨sx,sy,sz,hq⟩
  have m := (massEq u b q v hv pv).trans (funext fun E => funext fun L => (supplyPoint v u b q E L).symm)
  simp only [v,cy,cz] at m
  apply le_trans (priceBound u b q D f k x y z B U p)
  rw [composeEq _ _ _ _ _ _ _ _ _ m]
  simp only [m,le_refl]

theorem envelope (u b q D : ℕ) (B E : Rates)
    (U : ℕ → ℕ → ℕ → ℕ)
    (high : ∀ f k d, D ≤ d → d≤q-k → tailCost registered u b B f k d ≤ U f k d)
    (standard : ∀ f k x y z, E true f k x y z = broad registered u b q B f k)
    (localPart : ∀ f k x y z, E false f k x y z =
      if x<9 ∧ y<9 ∧ z<9 ∧ k+size x+size y+size z ≤ q then
        compose u b D (q-k-size x) y z
          (fun d => charge registered u b B false false f k x (clipped (q-k-size x) d y) d) (U f k)
      else price registered u b q D B f k x y z) :
    Below (step registered u b q D B) E := by
  intro w f k x y z
  cases w
  · rw [localPart]
    split
    · rename_i a
      exact composeBound u b q D f k x y z B _ a (fun d l r => high f k d l (by omega))
    exact le_rfl
  rw [standard]
  exact le_rfl
#print axioms envelope
end Alias29.PairLite.Tape.P1
