import ReaderKeyFree2752
import Uniform2754ImagesAddress

/-!
# Coefficient requests are installed addresses (VacuityAudit7_2752.md §2.2, requirement 3)

Every coefficient request `wirePrfHt l t g c (seed128 sk)` asked by `allTrees sk`, with `l < 4`,
`t < treesL l`, `g < nGrps l` and `c < grpCalls l g`, is `Images.request (seed128 sk) a` at the
address `addrOf l t g c` (`request_addrOf`, by `rfl`).  The address does not depend on the key,
and `treesL` matches `Images.trees` layer by layer (`trees_eq`).

So if two tables answer every installed address of their keys with the same word `w a`
(as `Images.install` does with the address word read from `r`), they satisfy `PrfAgree`
(`prfAgree_of_addr`).
-/
set_option autoImplicit false

namespace Uniform2752.Reader.KeyFree
open ShrincsGolf
open Uniform2752.Reader.PlaceLayers (treesL)
open Alias29.Images.FieldTree (wirePrfHt grpCalls nGrps)
open Alias29.Images.Tree (seed128)
open Alias29.U2754.Images (Address request trees)

theorem trees_eq (l : ℕ) (hl : l < 4) : trees ⟨l, hl⟩ = treesL l := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
    simp [trees, treesL]

/-- The installed address of a coefficient request. -/
def addrOf (l t g c : ℕ) (hl : l < 4) (ht : t < treesL l) (hg : g < nGrps l)
    (hc : c < grpCalls l g) : Address :=
  ⟨⟨⟨l, hl⟩, ⟨t, by rw [trees_eq l hl]; exact ht⟩, ⟨g, hg⟩⟩, ⟨c, hc⟩⟩

theorem request_addrOf (seed : BitVec 128) (l t g c : ℕ) (hl : l < 4) (ht : t < treesL l)
    (hg : g < nGrps l) (hc : c < grpCalls l g) :
    request seed (addrOf l t g c hl ht hg hc) = wirePrfHt l t g c seed := rfl

/-- Tables answering the installed addresses of their keys by a common word agree at the
coefficient requests. -/
theorem prfAgree_of_addr (sk sk' : SecretKey) (x x' : Query → BitVec 256) (w : Address → BitVec 256)
    (h : ∀ a, x (request (seed128 sk) a) = w a) (h' : ∀ a, x' (request (seed128 sk') a) = w a) :
    PrfAgree sk sk' x x' := by
  intro l t g c hl ht hg hc
  have e := h (addrOf l t g c hl ht hg hc)
  have e' := h' (addrOf l t g c hl ht hg hc)
  rw [request_addrOf] at e e'
  exact e.trans e'.symm

#print axioms trees_eq
#print axioms prfAgree_of_addr
end Uniform2752.Reader.KeyFree
