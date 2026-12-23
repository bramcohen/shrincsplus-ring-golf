import Uniform2754LightScreenAway
import Uniform2754LightScreenSaltRead

/-! UNTESTED. The live hash of a refreshed key off the secret addresses.

Replacing the key table `z.2` by the filled table `t = fill ok z.1 z.2 r` changes the patched table of the search only through the picks of the two placements. `install_congr`: if a placement picks the
same addresses at the two tables and the tables agree at `d`, the installs agree at `d`. `patched_congr` applies it to the left and then the root install. `liveHash_off` then gives the live hash
of the refreshed key equal to the live hash of the original key at every query that is no secret address (`table_fill_off` and `otherReply` for the merged table).
Required, not proved: pick stability under the fill, namely `hpl`, the left picks at the filled table are the left picks at the key table, and `hpr`, the root picks at the left install are the
same at the two tables. The `fixed` field of `Placement` cannot give it, since the fill also changes entries off the picks; the invariance has to come from the picks reading only entries that the
fill leaves alone (the site and book addresses, plain by `ScreenLeftTag` and `ScreenRootTag`). Player queries are not treated here: for an unframed query `mergeH` reads the table, so the player reading
a non-secret query sees the same value for the original and the refreshed key; its reading of a secret address is the obstruction reported separately. -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 3600

/-- UNTESTED. Installs agree at an address when the picks agree and the tables agree there. -/
theorem install_congr {D J : Type} (p : Placement D J) (x t : D → Ans) (v : J → Ans) (d : D)
    (hp : p.pick t = p.pick x) (ha : t d = x d) : p.install t v d = p.install x v d := by
  unfold Placement.install
  rcases Classical.em (∃ i, p.pick x i = d) with e | e
  · have e' : ∃ i, p.pick t i = d := by rw [hp]; exact e
    rw [dif_pos e', dif_pos e]
    have h1 : p.pick x e'.choose = d := by rw [← hp]; exact e'.choose_spec
    have : e'.choose = e.choose := (p.pick x).injective (h1.trans e.choose_spec.symm)
    rw [this]
  · have e' : ¬ ∃ i, p.pick t i = d := by rw [hp]; exact e
    rw [dif_neg e', dif_neg e]
    exact ha

variable {D : Finset Query}

/-- UNTESTED. The patched table at an address is unchanged by a table with the same picks that agrees there. -/
theorem patched_congr (p : Search D) (sk : SecretKey) (x t : D → Ans) (v : Sites → Ans) (y : Ans) (d : D)
    (hpl : (p.order.left sk).pick t = (p.order.left sk).pick x)
    (hpr : (p.order.root sk).pick ((p.order.left sk).install t v) = (p.order.root sk).pick ((p.order.left sk).install x v))
    (ha : t d = x d) :
    p.patched (sk,t) v y d = p.patched (sk,x) v y d := by
  unfold Search.patched
  exact install_congr _ _ _ _ d hpr (install_congr _ x t v d hpl ha)

/-- UNTESTED. The live hash of the refreshed key equals that of the key at every query that is no secret address. -/
theorem liveHash_off (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (q : Query)
    (hq : ∀ m, q ≠ secretAt x.1.1 m)
    (hpl : ((search (factory sites roots cb)).order.left x.1.1).pick (Salted.fill ok x.1.1 x.1.2 r) =
      ((search (factory sites roots cb)).order.left x.1.1).pick x.1.2)
    (hpr : ((search (factory sites roots cb)).order.root x.1.1).pick
        (((search (factory sites roots cb)).order.left x.1.1).install (Salted.fill ok x.1.1 x.1.2 r) v) =
      ((search (factory sites roots cb)).order.root x.1.1).pick
        (((search (factory sites roots cb)).order.left x.1.1).install x.1.2 v))
    (hframe : frame q = none) :
    liveHash sites roots cb (Salted.refreshed ok x r) fib T v y q = liveHash sites roots cb x fib T v y q := by
  unfold liveHash
  rw [otherReply _ fib T q hframe, otherReply _ fib T q hframe]
  by_cases hD : q ∈ D
  · rw [on_table _ q hD, on_table _ q hD]
    exact patched_congr _ x.1.1 x.1.2 _ v y ⟨q,hD⟩ hpl hpr
      (Salted.fill_off ok x.1.1 x.1.2 r ⟨q,hD⟩ (fun m e => hq m (congrArg Subtype.val e)))
  · unfold table extend
    rw [dif_neg hD, dif_neg hD]

#print axioms install_congr
#print axioms liveHash_off
end
end Alias29.Shortage.Replay
