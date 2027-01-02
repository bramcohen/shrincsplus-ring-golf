import SignLogA5MatchPair2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open WordMem
open Uniform2752.Digest (Place)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (limitAt)
open Signer.OwnerTip (w)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

structure Fixed (h : Height) (p : Place) (s : MachineState) : Prop where
  headers : Stores.Owner.LogRows.JoinHeaders.Installed h s
  installed : ∀ i, 1 ≤ i → i < h.count → word s (framePtr i) 12 =
    ((Stores.atByte (Stores.Owner.Heap.rowModulus (Stores.Owner.moduli h) 1 i)).truncate 32).zeroExtend 64
  control : (s.getMem 0x100008).toNat = Packets.pos p
  tree : (s.getMem 0x2008).toNat = Packets.pos p

structure Descriptors (h : Height) (p : Place) (s t : MachineState) : Prop where
  left : Fixed h p s
  right : Fixed h p t
  limits : ∀ i, 1 ≤ i → i < 2*h.count → limitAt t i = limitAt s i
  root : word s (framePtr 1) 12 = Uniform2752.JoinLabel.divisor 128
  divisors : ∀ i, 1 ≤ i → i < h.count → word t (framePtr i) 12 = word s (framePtr i) 12

theorem firstFixed (start : SearchStart h s t) (hdr : Stores.Owner.LogRows.JoinHeaders.Installed h t)
    (atPos : OfferAt p t) : Fixed h p t := by
  obtain ⟨_,ready,eq⟩ := start.installed
  have tree := (congrArg BitVec.toNat eq).trans atPos.pos
  exact ⟨hdr,fun i lo hi => congrArg (BitVec.zeroExtend 64) (ready.innerAt i lo hi).modulus,(congrArg BitVec.toNat (ready.position.trans ready.posCopy.symm)).trans tree,tree⟩

theorem rootAt (start : SearchStart h s t) :
    word t (framePtr 1) 12 = Uniform2752.JoinLabel.divisor 128 := by
  obtain ⟨_,ready,_⟩ := start.installed
  have e := (ready.innerAt 1 le_rfl (by cases h <;> decide)).modulus
  have m : Stores.Owner.Heap.rowModulus (Stores.Owner.moduli h) 1 1 = 128 := by cases h <;> rfl
  rw [m] at e
  exact congrArg (BitVec.zeroExtend 64) e

theorem descriptors {x : Paid} {d w a b : MachineState} {y : ℕ}
    (f : Front x d w y a b s t) : Descriptors (height x.p) x.p s t :=
  ⟨firstFixed f.pair.first f.headers.1 f.offers.1,firstFixed f.pair.second f.headers.2 f.offers.2,
    fun i lo hi => congrArg BitVec.toNat (f.initial.limits i lo hi),rootAt f.pair.first,f.initial.divisors⟩

def StaticWords (h : Height) (s u : MachineState) :=
  ∀ i, 1 ≤ i → i < 2*h.count → ∀ z : Word, z = 8 ∨ z = 32 →
    u.getMem (framePtr i+z) = s.getMem (framePtr i+z)

structure Transfer (h : Height) (s u : MachineState) : Prop where
  words : StaticWords h s u
  control : u.getMem 0x100008 = s.getMem 0x100008
  packet : u.getMem 0x2008 = s.getMem 0x2008 ∨ u.getMem 0x2008 = s.getMem 0x100008

theorem Fixed.move (f : Fixed h p s) (l : Transfer h s u) : Fixed h p u := by
  refine ⟨fun j lo hi => (l.words j lo (by omega) _ (.inr rfl)).trans (f.headers j lo hi),
    ?_,(congrArg BitVec.toNat l.control).trans f.control,?_⟩
  · intro i lo hi
    rw [← f.installed i lo hi,word,word,show alignToDword (12#64) = 8#64 from rfl,
      l.words i lo (by omega) _ (.inl rfl)]
  rcases l.packet with tree|control
  · rw [tree,f.tree]
  · rw [control,f.control]

theorem Transfer.limit (l : Transfer h s u) (lo : 1 ≤ i) (hi : i < 2*h.count) :
    limitAt u i = limitAt s i := by
  rw [limitAt,limitAt,word,word,show alignToDword (8#64) = 8#64 from rfl,
    l.words i lo hi _ (.inl rfl)]

theorem Transfer.divisor (l : Transfer h s u) (lo : 1 ≤ i) (hi : i < h.count) :
    word u (framePtr i) 12 = word s (framePtr i) 12 := by
  rw [word,word,show alignToDword (12#64) = 8#64 from rfl,
    l.words i lo (by omega) _ (.inl rfl)]

theorem Descriptors.move (d : Descriptors h p s t) (l : Transfer h s u) (r : Transfer h t v) :
    Descriptors h p u v :=
  ⟨d.left.move l,d.right.move r,
    fun i lo hi => (r.limit lo hi).trans ((d.limits i lo hi).trans (l.limit lo hi).symm),
    (l.divisor (i := 1) le_rfl (by cases h <;> decide)).trans d.root,
    fun i lo hi => (r.divisor lo hi).trans ((d.divisors i lo hi).trans (l.divisor lo hi).symm)⟩

theorem spanStatic (hi : i < 128) (z : Word) (off : z = 8 ∨ z = 32) :
    0x101000 ≤ (framePtr i+z).toNat ∧ (framePtr i+z).toNat < 0x103000 ∧
      ((framePtr i+z).toNat%64 = 8 ∨ (framePtr i+z).toNat%64 = 32) := by
  have val : z.toNat = 8 ∨ z.toNat = 32 := by rcases off with rfl|rfl <;> decide
  have := Stores.Owner.Lazy.frame_nat hi
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem Transfer.off (h : Height) (l : OffCursor s u) : Transfer h s u := by
  refine ⟨?_,l _ (by decide),.inl (l _ (by decide))⟩
  intro i lo hi z off
  have := width h
  have span := spanStatic (i := i) (by omega) z off
  apply l
  intro eq
  rw [eq] at span
  exact absurd span (by decide)

theorem Transfer.scan (hi : j < 128) (l : Stores.Owner.Lazy.Change (Deep.linked h s) u j) :
    Transfer h s u := by
  refine ⟨?_,l.outside hi _ (by decide),.inl (l.outside hi _ (by decide))⟩
  intro i lo high z off
  have := width h
  have span := spanStatic (i := i) (by omega) z off
  apply l.mem
  intro eq
  rw [eq] at span
  have := Stores.Owner.Lazy.frame_nat hi
  have val : (24 : Word).toNat = 24 := rfl
  rw [BitVec.toNat_add_of_lt (by omega)] at span
  omega
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update bump endAt limitAt Drawn)
open Cache (Slot)
open Stores.Owner.Heap (width)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (menu_update baseAt)
open Stores.OwnerOffer.Callback (Resume)
open Reload (answered reload callbackHeap)
variable {A c : ℕ → ℕ} {L M : Finset (Slot h)} {b d : MachineState} {r : ℕ}

theorem Transfer.update (h : Height) (up : Update s u j 1) (stable : StableWords s u)
    (packet : u.getMem 0x2008 = s.getMem 0x2008) : Transfer h s u := by
  refine ⟨?_,stable.pos,.inl packet⟩
  intro i lo hi z off
  have := width h
  have span := spanStatic (i := i) (by omega) z off
  have fp := Stores.Owner.Lazy.frame_nat up.bound
  refine up.keep _ (by omega) (by omega) ?_ ?_
  · intro eq
    rw [eq,fp] at span
    omega
  · intro eq
    have val : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at span
    omega

theorem Transfer.callback {x : Paid} (f : answered x h s u)
    (resume : Resume (rootTree h) (atOffer h s) u) : Transfer h s (reload h u) := by
  unfold answered at f
  refine ⟨?_,(Preserved.callback f.frame).pos,.inr resume.pos⟩
  intro i lo hi z off
  have := width h
  have span := spanStatic (i := i) (by omega) z off
  exact callbackHeap f _ (by omega)

theorem Descriptors.tip (f : Descriptors h p s t) (a : Book A c L s t)
    {q : Hash} {len : ℕ} (walk : OwnerWalk q p s t u v len)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (l : AtTip h c s j) (z : AtTip h c t j)
    (left : OfferAt p s) (right : OfferAt p t)
    (out : Append.Extended q M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Descriptors h p u v := by
  have := width h
  obtain ⟨_,_,x,y,_⟩ := out.calls
  have one := menu_update (j := j) (by omega) (l.entry a.left leaf hi).1 x
  have two := menu_update (j := j) (by omega) (z.entry a.right leaf hi).1 y
  exact f.move (Transfer.update h one walk.left
    (x.position.trans (BitVec.eq_of_toNat_eq (left.pos.trans f.left.tree.symm))))
    (Transfer.update h two walk.right
    (y.position.trans (BitVec.eq_of_toNat_eq (right.pos.trans f.right.tree.symm))))

theorem Descriptors.matchPair (f : Descriptors h p s t) (ok : Sound A c L s t) (oracle : Hash)
    (l : MatchedRow h A c b s j n k r) (z : MatchedRow h A c d t j n k r)
    (deep : 4 ≤ j) (hi : j < h.count) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26) :
    ∃ u v, OwnerWalk oracle p s t u v (7*c j+55) ∧ Sound A (bump c j 1) L u v ∧
      Returned h A c s u j n (k+r+1) ∧ Returned h A c t v j n (k+r+1) ∧
      (∃ m flag, HT3.Matched.Table s (c j) m ∧
        WriteAt h A c j s u (oracle (OwnerMatched.request s)) m flag) ∧ v.getReg .x26 = u.getReg .x26 ∧ Descriptors h p u v := by
  have header := f.left.headers j (by omega) hi
  have tag : (s.getMem (framePtr j+32)).toNat % 4096 = 1536 := by
    rw [header]
    exact Stores.Owner.LogRows.JoinHeaders.residue (Stores.Owner.LogRows.JoinHeaders.plan h) hi (by omega)
  obtain ⟨u,v,walk,book,one,two,write,veto⟩ :=
    ok.matchPair oracle p l z deep hi draw room (f.limits j (by omega) (by omega))
      (f.divisors (j/2) (by omega) (by omega))
      ((f.right.headers j (by omega) hi).trans header.symm) tag
      (BitVec.eq_of_toNat_eq (f.right.tree.trans f.left.tree.symm)) f.left.tree same
  exact ⟨u,v,walk,book,one,two,write,veto,f.move (Transfer.update h one.update walk.left one.tree)
    (Transfer.update h two.update walk.right two.tree)⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Cache (Slot)
open Signer.OwnerTip (w)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reload
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

abbrev MenuRelation := Height → MachineState → MachineState → Prop

class MenuMoves (D : MenuRelation) : Prop where
  move : ∀ {h s t u v}, D h s t → KeptCopy s u → KeptCopy t v → D h u v

instance menuDataMoves : MenuMoves MenuData := ⟨fun d l r => d.move l r⟩

structure ContextFor (D : MenuRelation) (h : Height) (p : Place) (s t : MachineState) : Prop where
  desc : Descriptors h p s t
  data : D h s t

abbrev Context := ContextFor MenuData

theorem copyOff (f : OffCursor s u) : KeptCopy s u := by
  refine ⟨(cursorStable f).quiet.low,?_⟩
  intro z lo hi
  apply f
  rintro rfl
  exact absurd hi (by decide)

theorem copyAnswer (f : answered x h s u) : KeptCopy s (reload h u) := by
  unfold answered at f
  have keep := callbackCopy f.frame
  exact ⟨fun z hz => keep.inputs z hz,fun z lo hi => keep.labels z lo hi⟩

section
variable {D : MenuRelation} [MenuMoves D]

theorem ContextFor.off (d : ContextFor D h p s t) (f : OffCursor s u) (g : OffCursor t v) :
    ContextFor D h p u v :=
  ⟨d.desc.move (.off h f) (.off h g),MenuMoves.move d.data (copyOff f) (copyOff g)⟩

theorem ContextFor.reach (d : ContextFor D h x.p l r) (path : Reach x h c q l r ys s t xs) :
    ContextFor D h x.p s t := by
  induction path with
  | start => exact d
  | next before st scan left right gl gr ih =>
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    have step := ih.off f g
    exact ⟨step.desc.move (.callback left gl) (.callback right gr),
      MenuMoves.move step.data (copyAnswer left) (copyAnswer right)⟩

theorem ContextFor.empty {i j : MachineState} (d : ContextFor D h x.p s t)
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v i j) : ContextFor D h x.p i j :=
  let ⟨⟨f,g⟩,fi,gj⟩ := emptyOff st scan moved
  (d.off f g).off fi gj

end

#print axioms menuDataMoves
#print axioms ContextFor.off
#print axioms ContextFor.reach
#print axioms ContextFor.empty

theorem bucketContext {P : MachineState → Prop} {a b e w y z : MachineState} {target B : ℕ}
    (f : Front x e w target y z a b) (launch : Launch x e w) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (ctx : Context h x.p l r)
    (post : OnHit P x h c q a b l r ys)
    (empty : ∀ {s t u v i j}, Reach x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j → Context h x.p i j →
      pairBudgetFor P x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    pairBudgetFor P x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  apply bucketReads f launch init eq room held st live post
  intro s t u v i j path now scan moved keep sound
  exact empty path now scan moved keep sound ((ctx.reach path).empty now scan moved)
end

#print axioms bucketContext
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
