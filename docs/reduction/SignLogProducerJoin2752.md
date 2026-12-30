# Joining the owner, four draws and four tree paths

Use SignLogLinkedCuts2752 at k = profileIndex a and fix one physical
head and o from SignLogActualSiblings2752. Write w for the head with
o.fields k attached. The following intermediate statement allows each
part of the creation history to be proved separately.

For P : Fin 4 → Pair and D : (l : Fin 4) → Draw.Entry l.val take
a node X, owner endpoint Z, four selected tips T l, four opposite
tip values B l, four endpoints E l and the last HT3 opposite V.
Use these equations and relations.

* X = PathMerge.parent (RootWords.answer a w h). Owner from X to Z
  uses (OwnerRoot.location a).val, repeats k 0, start k 0 and
  LoadedPath.direction a. Its last Label and pairAt give P 0.
* Each Draw.decode l.val (bits h a l (P l)) is some (D l), its word
  is covered, (D l).carry = B l % newCT l.val,
  (w.leaf l).val = B l / newCT l.val, and B l < LayerCheck.radix l.
  T l equals the low 128 bits of LayerBudget.node h a w l (D l).
* Use Edges at each l with lf = BitVec.ofNat 64 (DrawEntry.leaf a l),
  tree = DrawEntry.tree a l, children T l and BitVec.ofNat 128 (B l),
  endpoint E l. At i.castSucc require Label for handoff k i.succ and
  E i.castSucc, and P i.succ equal to pairAt there with the terminal
  direction. At 3 require the bound, field, token, low label and root
  equations of Edges.top at V, with token (Digest.layout a).2.

Then Cuts h a w pk P D holds. Rewrite the owner start by the first
equation, apply Owner.ordered, and use the P 0 equation. For each draw
substitute the quotient and carry in combined and commute multiplication
to apply Nat.div_add_mod. This gives both the range for screen_some
and the sibling value in children. Rewrite the other child by the tip
equation. Each lower cut is now Edges.lower followed by the corresponding
pair equation. The top cut is Edges.top. Thus producer_of_fields applies.

This join makes no assumption that an arbitrary decoded draw passes.
The bounds and coverage come from the winning draw. The X and T
equations still require the row and column inductions of
SignLogSelectedWitness2752, and the ordered edges require the physical
creation history.
