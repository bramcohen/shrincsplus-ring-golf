import Uniform2754ChainCompactPages
namespace Uniform2754.ChainCompact.Full.Address
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def table : ℕ → ℕ
  | 2 => 0xd8340c42d0a02206c13028000b02c0a82708c1e060110240008c2308c210781a0540f0200006c1b06c1b064160480d01c0005014050140501203c0b018000380e0380e0380e030090140002409024090240902407010000140501405014050140500c0000802008020080200802008000000000000000000000000000
  | 3 => 0x36cd8348c82e4a4220640dc00290a42849b244821b4510b4001dc771dc741b864154400900014c5314c531404a10031070000dc370dc370dc340b8240540008822088220882207c1903c0004c1304c1304c1304c1002800024090240902409024090180000c0300c0300c0300c0300c000000000000000000000000000
  | 4 => 0xb2ac6af2a8a164d7e581370007b9ee7a9e0731a95c51d2940052549525454ed27410cc1e000344d1344d1334c32bc8c150001f47d1f47d1f4791bc5b0e0001144511445114451043708c000882208822088220881e050000380e0380e0380e0380e0280001004010040100401004010000000000000000000000000000
  | _ => 0

def gap (d n a : ℕ) := fieldAt 10 (table d) (10*n + min 9 a)

theorem gap_eq (d n a : ℕ) (hd : d=2 ∨ d=3 ∨ d=4) (hn : n ≤ 9) :
    gap d n a = Mix.skip d n a := by
  have ok : [2,3,4].all (fun j => (List.range 10).all (fun k =>
      (List.range 10).all (fun x => decide (gap j k x = Mix.skip j k x)))) = true := by
    decide +kernel
  have i := List.all_eq_true.mp ok d (by simpa using hd)
  have j := List.all_eq_true.mp i n (List.mem_range.mpr (by omega))
  have k := of_decide_eq_true (List.all_eq_true.mp j (min 9 a) (List.mem_range.mpr (by omega)))
  simpa only [gap,show min 9 (min 9 a) = min 9 a by omega,Mix.skip,show n-min 9 a = n-a by omega] using k

def rank4 (n : ℕ) (s : Mix.State) :=
  gap 4 n s.k + gap 3 (n-s.k) s.x + gap 2 (n-s.k-s.x) s.y + s.h

theorem rank4_eq (n : ℕ) (s : Mix.State) (hn : n ≤ 9) :
    rank4 n s = Mix.rank n (End.state4 s) := by
  rw [rank4,gap_eq _ _ _ (by decide) hn,gap_eq _ _ _ (by decide) (by omega),
    gap_eq _ _ _ (by decide) (by omega)]
  simp only [Mix.rank,End.state4,Nat.sub_zero,Mix.skip,Nat.sub_self,zero_add]

def addr (q b : ℕ) (s : Mix.State) (high : Bool) :=
  let n := Page.cap q
  if b=0 then s.k else if b=1 then gap 3 n s.k + gap 2 (n-s.k) s.x + s.y else
  if (high && decide (3 ≤ b)) = true ∧ 0 < End.endWidth n s then
    (n+4).choose 4 + rank4 (n-1) s else rank4 n s

theorem addr_eq (q b : ℕ) (s : Mix.State) (high : Bool) :
    addr q b s high = Page.address q b s high := by
  have hn : Page.cap q ≤ 9 := min_le_left _ _
  unfold addr Page.address End.page
  simp only [gap_eq 3 _ _ (by decide) hn,gap_eq 2 (Page.cap q-s.k) _ (by decide) (by omega),
    rank4_eq (Page.cap q) s hn,rank4_eq (Page.cap q-1) s (by omega)]
  simp only [Mix.rank,End.state4,Nat.sub_zero,Mix.skip,Nat.sub_self,zero_add]

#print axioms addr_eq
end Uniform2754.ChainCompact.Full.Address
