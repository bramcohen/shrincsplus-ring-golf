import Uniform2752DescentRows
import Alias29ColumnEagerInv

/-! The prefix invariant of PlayerDescent2752.md, in the parts that hold for any helper family.

* `Event.mem_mono`: the helper closure is monotone in the helpers.  If every helper of `a` is a
  helper of `b`, a closure location for `a` is one for `b`.  So `C_i ⊆ C*` once `H_i ⊆ H*`.
* `Scan2754P.gathered_mono`: `gathered` is monotone in the digest list.
* `Scan2754P.gathered_grow`: along `Grow` of the eager core (`Alias29ColumnEagerInv`), the gathered
  helpers of the earlier core are among those of the later one.
* `Scan2754P.mem_prefix`: a closure location at the helpers gathered from an earlier core is one
  at the helpers gathered from a later core.

Left to the application: `H_i ⊆ gathered P sd_i p₀`, that is, each processed present sign lookup
at `p₀` has its digest in the core's `sd` (Opening grant §2), and `Grow` between the cores, which
`etouch_props`, `ehqLookup_props` and `esignLookup_props` give step by step.
-/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Event
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Cover
open _root_.Alias29.Digest (Ticket)

theorem mem_mono {H L : Type} (k : Fin 3) (a : H → Ticket) (b : L → Ticket) (A : ℕ → ℕ)
    (sub : ∀ h, ∃ l, b l = a h) {j : ℕ} {i : Site} {e : ℕ} (m : Mem k a A j i e) :
    Mem k b A j i e := by
  induction m with
  | mate h j e hj le =>
    obtain ⟨l, el⟩ := sub h
    have s : step ((tapes k a).pos h j) (!((tapes k a).dir h j)) =
        step ((tapes k b).pos l j) (!((tapes k b).dir l j)) := by
      show step ((path k (a h)).site j) (!(turn (a h) j)) = step ((path k (b l)).site j) (!(turn (b l) j))
      rw [el]
    rw [s]
    exact InC.mate l j e hj (by
      show e ≤ mateDeg b l j
      unfold mateDeg at le ⊢
      rw [el]; exact le)
  | leaf h e le =>
    obtain ⟨l, el⟩ := sub h
    have s : (tapes k a).pos h 46 = (tapes k b).pos l 46 := by
      show (path k (a h)).site 46 = (path k (b l)).site 46
      rw [el]
    rw [s]
    exact InC.leaf l e (by
      show e ≤ leafDeg b l
      unfold leafDeg at le ⊢
      rw [el]; exact le)
  | join j i e hj le _ _ ih0 ih1 => exact InC.join j i e hj le ih0 ih1

#print axioms mem_mono
end Short2755.Primary.RootGame.Alias29.Event

namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
open _root_.Alias29.U2754.Digest (Answer Ticket Place)

theorem gathered_mono (P : _root_.Alias29.U2754.DigestP.Point) (xs ys : List Answer) (j : Place)
    (h : ∀ y ∈ xs, y ∈ ys) : gathered P xs j ⊆ gathered P ys j :=
  fun _ ⟨t, m, e⟩ => ⟨t, h t m, e⟩

theorem gathered_grow {G Msg : Type} (P : _root_.Alias29.U2754.DigestP.Point) (j : Place)
    (c c' : ShrincsGolfCandidate.Bgs4.Ext2899.R97.Core G Msg Answer)
    (g : _root_.Alias29.TableRun.Grow c c') : gathered P c.sd j ⊆ gathered P c'.sd j :=
  gathered_mono P c.sd c'.sd j g.sd

theorem mem_prefix (P : _root_.Alias29.U2754.DigestP.Point) (xs ys : List Answer) (j : Place)
    (k : Fin 3) (A : ℕ → ℕ) (h : ∀ y ∈ xs, y ∈ ys) {r : ℕ} {i : _root_.Short2755.Primary.RootGame.Alias29.Site}
    {e : ℕ}
    (m : Short2755.Primary.RootGame.Alias29.Event.Mem k (fun t : ↥(gathered P xs j) => t.val) A r i e) :
    Short2755.Primary.RootGame.Alias29.Event.Mem k (fun t : ↥(gathered P ys j) => t.val) A r i e :=
  Short2755.Primary.RootGame.Alias29.Event.mem_mono k _ _ A
    (fun t : ↥(gathered P xs j) => ⟨⟨t.val, gathered_mono P xs ys j h t.property⟩, rfl⟩) m

#print axioms gathered_grow
#print axioms mem_prefix
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
