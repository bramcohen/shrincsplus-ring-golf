import Uniform2754ChainPrefixProofOpenMinimum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 120000000
set_option maxRecDepth 50000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges


variable {D : Band (Mark (Fin n))} {l r u g : ℤ} {xs ys : Demand n}

theorem trailLower (e : D.Trail g u l r xs) (gap : g ≤ 5) (start : 0 ≤ r)
    (cost : ∀ a, D.allowed a → hop (D.left a) (D.right a)) :
    steps u ≤ steps r + xs.length := by
  induction e with
  | done => simp
  | @take l r a xs m _ _ ih =>
    have low := m.2.1
    have hi := m.2.2
    have ih' := ih (by omega)
    have c := cost a m.1
    let b := max 0 (D.left a-5)
    have q : b ≤ r := by unfold b; omega
    have p := c (r-b).toNat (by dsimp only [b] at *;omega)
    change steps (D.right a) ≤ steps (b+↑(r-b).toNat)+1 at p
    rw [show b+↑(r-b).toNat=r by omega] at p
    rw [List.length_cons]
    omega

theorem shortHops {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ} (a : Mark (Fin n))
    (m : (profile f p t 11).allowed a) :
    hop (Cover.L 11 a.i a.x) (Cover.R 11 a.i a.x) ∧ hop (2048-Cover.R 11 a.i a.x) (2048-Cover.L 11 a.i a.x) := by
  have hx : 0 ≤ a.x := m.2.1
  have hy : a.x ≤ size a.i := m.2.2.1
  have e : a.x.toNat ≤ 2^a.i := by
    have d : (a.x.toNat:ℤ) ≤ (2:ℤ)^a.i := by rw [Int.toNat_of_nonneg hx];exact hy
    exact_mod_cast d
  have c := bothHops a.i m.1 a.x.toNat e
  rw [Int.toNat_of_nonneg hx] at c
  exact c

theorem shortMinimum {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ} {y : ℤ}
    (e : Split f p t y g xs ys) (hg : g ≤ 5) : 8 ≤ xs.length + ys.length := by
  have h := trailLower e.before (by omega) le_rfl (fun a m => (shortHops (f:=f) (p:=p) (t:=t) a m.1).1)
  have k := trailLower e.after hg le_rfl (fun a m => (shortHops (f:=f) (p:=p) (t:=t) a m.1).2)
  have z : steps 0 = 0 := by decide +kernel
  have start := e.start
  have stop := e.bound
  have pos := e.pos
  have b := endCost g.toNat (by omega) (by omega) y.toNat (by omega)
  rw [Int.toNat_of_nonneg start,Int.toNat_of_nonneg (by omega : 0 ≤ g)] at b
  omega
#print axioms shortMinimum
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
