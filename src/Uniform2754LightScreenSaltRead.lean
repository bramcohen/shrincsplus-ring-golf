import Uniform2754LightScreenRenew

/-! UNTESTED. What the live hash reads at the secret address of a refreshed key.

`secretAt sk m` is a query that no frame covers (`secretFrame`), so the merged table answers it as the underlying table does (`otherReply`), and that table, at an address of `D`, is the entry
(`table_at`). `Placement.install` leaves an address untouched when no pick of the placement lands on it (`install_off`). The patched table of the search installs the left sites and then the root
over the key table; so the secret address keeps the key table entry as soon as no pick of the left placement at the key table, and no pick of the root placement at the left-installed table,
is salt-tagged, that is `qLow = 2` (`patched_secret`, premises `hl`, `hr`; the tag is the precise low bits of the address: `secretTag`). For the refreshed key the key table entry at the index
of `m` has the start `r m` (`atIndex`), so the live hash at the secret address reads the installed start (`liveHash_refreshed_salt`).
The two pick premises are not proved here: no public file states that the picks of the schedule placements are not salt-tagged. -/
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

/-- UNTESTED. An install leaves an address alone when no pick of the placement is there. -/
theorem install_off {D J : Type} (p : Placement D J) (x : D → Ans) (v : J → Ans) (d : D)
    (h : ∀ j, p.pick x j ≠ d) : p.install x v d = x d :=
  dif_neg (not_exists.mpr h)

variable {D : Finset Query} (ok : Salted.Contains D)

/-- UNTESTED. The patched table keeps the key table entry at the secret address, when no pick is salt-tagged. -/
theorem patched_secret (p : Search D) (z : Seed D) (v : Sites → Ans) (y : Ans) (m : Message)
    (hl : ∀ j, qLow ((p.order.left z.1).pick z.2 j).val ≠ 2)
    (hr : ∀ t j, qLow ((p.order.root z.1).pick t j).val ≠ 2) :
    p.patched z v y (Salted.index ok z.1 m) = z.2 (Salted.index ok z.1 m) := by
  have tag : qLow (Salted.index ok z.1 m).val = 2 := secretTag z.1 m
  unfold Search.patched
  rw [install_off _ _ _ _ (fun j e => hr _ j (by rw [e, tag]))]
  exact install_off _ _ _ _ (fun j e => hl j (by rw [e, tag]))

variable (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)

/-- UNTESTED. The live hash at the secret address of a refreshed key reads the installed start. -/
theorem liveHash_refreshed_salt (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab)
    (v : Sites → Ans) (y : Ans) (m : Message)
    (hl : ∀ j, qLow (((search (factory sites roots cb)).order.left x.1.1).pick
        (Salted.fill ok x.1.1 x.1.2 r) j).val ≠ 2)
    (hr : ∀ t j, qLow (((search (factory sites roots cb)).order.root x.1.1).pick t j).val ≠ 2) :
    start (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y (secretAt x.1.1 m)) = r m := by
  unfold liveHash
  rw [otherReply _ fib T _ (secretFrame x.1.1 m)]
  have e : secretAt x.1.1 m = (Salted.index ok x.1.1 m).val := rfl
  have hz : (Salted.refreshed ok x r).1 = (x.1.1, Salted.fill ok x.1.1 x.1.2 r) := rfl
  rw [e, table_at, hz, patched_secret ok (search (factory sites roots cb))
    (x.1.1, Salted.fill ok x.1.1 x.1.2 r) v y m hl hr]
  exact Salted.atIndex ok x.1.1 x.1.2 r m

#print axioms patched_secret
#print axioms liveHash_refreshed_salt
end
end Alias29.Shortage.Replay
