import LastReturn
import TrackReserve
import Tariff
import Seven
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll truncated

theorem groupedPrice (x : Phys) (v : Path) (seven : Bool) (n j y b : ℕ)
    (eq : n+1+j=43) (hj : 7≤j) (hy : 0<y ∧ y<2048)
    (choice : y=wanted x ∨ y=other x) (ok : seven=true → y%256≠0)
    (touchAt : touch (edge v n) (edge (liftPath x) n))
    (final : ∀ i, n < i → i<43 → ¬touch (edge v i) (edge (liftPath x) i))
    (m : realizes v (truncated x v 43))
    (hl : (truncated x v 43).rest=2*2^j)
    (init : (truncated x v 43).marks ≠ []) :
    umean Path (fun w => if realizes w (truncated x v 43) ∧ Joint.terminal w y b then 1 else 0) ≤
      rolled x v 43 * (aliases seven * aliasUnit seven j / 1024) := by
  let p := truncated x v 43
  have st : p.marks=[] → p.same=true := fun u => (init u).elim
  have lim : j<44 := by omega
  cases seven with
  | true =>
    apply (grouped p _ y b hl st).trans
    rw [Nat.cast_pow,Nat.cast_ofNat]
    apply mul_le_mul (fullyPaid x v 43) _ (by positivity) ((massNN _).trans (fullyPaid _ _ _))
    apply (sevenRate _ y j (by omega) (ok rfl) lim).trans
    simp only [aliases,aliasUnit,recent,if_true,if_neg (show ¬j<7 by omega)]
    split_ifs <;> first | omega | norm_num
  | false =>
    have d : child (edge v n) ≠ child (edge (liftPath x) n) :=
      fun h => final (n+1) (by omega) (by omega) (.inl (nextMatch _ _ _ (by omega) h))
    obtain ⟨δ,hd,u,a⟩ := endStart x v p m n j eq st hl touchAt d
    obtain ⟨e,he,t⟩ := endStop x y choice
    apply (groupedRate p (liftPath x) j y b hl st hy lim δ e hd he u t).trans
    have q := tariff j hj δ _ (boostNN v (liftPath x) n) (fun k z => by
      rw [boost,if_pos ⟨by omega,a z⟩])
    apply (mul_le_mul_of_nonneg_left q (massNN p)).trans
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right (saved x v n ⟨by omega,touchAt⟩ final)
    unfold aliases aliasUnit recent
    split_ifs <;> norm_num
#print axioms groupedPrice
end
end Short2755.Primary.Trio.Track
