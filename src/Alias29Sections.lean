import Mathlib.Tactic.Eval
import Alias29Window
namespace Alias29.Images.Sections
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option exponentiation.threshold 120000
def repack (xs : List (BitVec 32)) : Nat :=
  xs.foldr (fun x acc => x.toNat + (acc <<< 32)) 0

def packedKeygen : Nat := eval% (repack Keygen.code)
def packedSign : Nat := eval% (repack Sign.code)
def packedVerify : Nat := eval% (repack Verify.code)
def CODE_kg_start : Nat := eval% (slice packedKeygen 0 34)
def CODE_kg_patch_tail : Nat := eval% (slice packedKeygen 34 4)
def CODE_ms_go : Nat := eval% (slice packedKeygen 38 16)
def CODE_ms_search : Nat := eval% (slice packedKeygen 54 361)
def CODE_ms_base : Nat := eval% (slice packedKeygen 415 5)
def CODE_ms_kids : Nat := eval% (slice packedKeygen 420 15)
def CODE_ms_hjoin : Nat := eval% (slice packedKeygen 435 15)
def CODE_ms_htip : Nat := eval% (slice packedKeygen 450 24)
def CODE_ms_append : Nat := eval% (slice packedKeygen 474 14)
def CODE_ms_link : Nat := eval% (slice packedKeygen 488 33)
def CODE_ms_mark : Nat := eval% (slice packedKeygen 521 28)
def CODE_ms_twins : Nat := eval% (slice packedKeygen 549 78)
def CODE_ms_pair : Nat := eval% (slice packedKeygen 627 10)
def CODE_ms_next_pair : Nat := eval% (slice packedKeygen 637 18)
def CODE_ms_read : Nat := eval% (slice packedKeygen 655 30)
def CODE_kg_prefix : Nat := eval% (slice packedKeygen 685 12)
def CODE_hout_nodem : Nat := eval% (slice packedKeygen 697 13)
def CODE_hash_merge_m : Nat := eval% (slice packedKeygen 710 20)
def CODE_run_chain : Nat := eval% (slice packedKeygen 730 45)
def CODE_kg_rodec : Nat := eval% (slice packedKeygen 775 21)
def CODE_mulmod : Nat := eval% (slice packedKeygen 796 50)
def CODE_coefs : Nat := eval% (slice packedKeygen 846 80)
def CODE_poly_at : Nat := eval% (slice packedKeygen 926 21)
def CODE_leaf_pos : Nat := eval% (slice packedKeygen 947 7)
def CODE_ht_leaf : Nat := eval% (slice packedKeygen 954 109)
def CODE_ht_tree : Nat := eval% (slice packedKeygen 1063 87)
def CODE_fold_buf : Nat := eval% (slice packedKeygen 1150 7)
def CODE_run_fold : Nat := eval% (slice packedKeygen 1157 79)
def CODE_KG_fold_go : Nat := eval% (slice packedKeygen 1236 1)
def CODE_KG_dbl : Nat := eval% (slice packedKeygen 1237 36)
def CODE_kg_root : Nat := eval% (slice packedKeygen 1273 84)
def CODE_sg_start : Nat := eval% (slice packedSign 0 284)
def CODE_SG_ms_far : Nat := eval% (slice packedSign 284 4)
def CODE_hout_node_c1 : Nat := eval% (slice packedSign 935 12)
def CODE_sg_mt_pad : Nat := eval% (slice packedSign 1025 21)
def CODE_SG_ht_leaf : Nat := eval% (slice packedSign 1204 109)
def CODE_sg_ro_pad : Nat := eval% (slice packedSign 1400 25)
def CODE_divmod_128_64 : Nat := eval% (slice packedSign 1425 18)
def CODE_check_hmsg : Nat := eval% (slice packedSign 1443 94)
def CODE_decode_hmsg_fields : Nat := eval% (slice packedSign 1537 283)
def CODE_build_dp0_only : Nat := eval% (slice packedSign 1820 47)
def CODE_unrank_wots : Nat := eval% (slice packedSign 1867 53)
def CODE_unrank_half : Nat := eval% (slice packedSign 1920 15)
def CODE_store_le_bytes : Nat := eval% (slice packedSign 1935 6)
def CODE_muladd_limbs32 : Nat := eval% (slice packedSign 1941 15)
def CODE_bgs_sign : Nat := eval% (slice packedSign 1956 270)
def CODE_sg_pad : Nat := eval% (slice packedSign 2226 60)
def CODE_restore : Nat := eval% (slice packedSign 2286 15)
def CODE_ht_open3 : Nat := eval% (slice packedSign 2301 9)
def CODE_open_pad : Nat := eval% (slice packedSign 2310 36)
def CODE_ht_sign : Nat := eval% (slice packedSign 2346 245)
def CODE_hs_path : Nat := eval% (slice packedSign 2591 23)
def CODE_hs_pad : Nat := eval% (slice packedSign 2614 5)
def CODE_pack_sig : Nat := eval% (slice packedSign 2619 242)
def CODE_SG_fold_go : Nat := eval% (slice packedSign 2947 1)
def CODE_salt_tail : Nat := eval% (slice packedSign 2948 13)
def CODE_u1_offers : Nat := eval% (slice packedSign 2961 43)
def CODE_u_stop : Nat := eval% (slice packedSign 3004 18)
def CODE_u_offer : Nat := eval% (slice packedSign 3022 34)
def CODE_u_word : Nat := eval% (slice packedSign 3056 27)
def CODE_u_hit : Nat := eval% (slice packedSign 3083 24)
def CODE_u2_root : Nat := eval% (slice packedSign 3107 67)
def CODE_hs_again : Nat := eval% (slice packedSign 3174 23)
def CODE_hs_pre0 : Nat := eval% (slice packedSign 3197 55)
def CODE_fold_ok : Nat := eval% (slice packedSign 3252 27)
def CODE_SG_dbl : Nat := eval% (slice packedSign 3279 43)
def CODE_vf_start : Nat := eval% (slice packedVerify 0 100)
def CODE_divmod_144_nhtx : Nat := eval% (slice packedVerify 197 25)
def CODE_load_le_bytes : Nat := eval% (slice packedVerify 732 11)
def CODE_load_le_15 : Nat := eval% (slice packedVerify 743 43)
def CODE_divmod_limbs32 : Nat := eval% (slice packedVerify 786 16)
def CODE_unpack_sig : Nat := eval% (slice packedVerify 802 170)
def CODE_bgs_verify : Nat := eval% (slice packedVerify 972 279)
def CODE_ht_verify : Nat := eval% (slice packedVerify 1251 244)
def CODE_path_slots : Nat := eval% (slice packedVerify 1495 58)
def CODE_fold_go : Nat := eval% (slice packedVerify 1639 1)
def CODE_fold_ok_pad : Nat := eval% (slice packedVerify 1640 8)
def CODE_spare_bit : Nat := eval% (slice packedVerify 1648 6)
def CODE_dbl_stub : Nat := eval% (slice packedVerify 1681 39)
def CODE_vf_root : Nat := eval% (slice packedVerify 1720 3)
def CODE_vf_packed : Nat := eval% (slice packedVerify 1723 83)
def CODE_vf_join : Nat := eval% (slice packedVerify 1806 37)
theorem keygenCode : Keygen.image.code = unpack 32 1357 packedKeygen := by
  have field : Alias29.Streams.fields.getD 3 0 = packedKeygen := rfl
  simp only [Keygen.image, Keygen.code, field]
theorem keygen_CODE_kg_start_at : CodeAt Keygen.image Keygen.PC_CODE_kg_start (unpack 32 34 CODE_kg_start) :=
  sectionAt Keygen.image Keygen.PC_CODE_kg_start packedKeygen 1357 0 34 CODE_kg_start
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_kg_patch_tail_at : CodeAt Keygen.image Keygen.PC_CODE_kg_patch_tail (unpack 32 4 CODE_kg_patch_tail) :=
  sectionAt Keygen.image Keygen.PC_CODE_kg_patch_tail packedKeygen 1357 34 4 CODE_kg_patch_tail
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_go_at : CodeAt Keygen.image Keygen.PC_CODE_ms_go (unpack 32 16 CODE_ms_go) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_go packedKeygen 1357 38 16 CODE_ms_go
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_search_at : CodeAt Keygen.image Keygen.PC_CODE_ms_search (unpack 32 361 CODE_ms_search) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_search packedKeygen 1357 54 361 CODE_ms_search
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_base_at : CodeAt Keygen.image Keygen.PC_CODE_ms_base (unpack 32 5 CODE_ms_base) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_base packedKeygen 1357 415 5 CODE_ms_base
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_kids_at : CodeAt Keygen.image Keygen.PC_CODE_ms_kids (unpack 32 15 CODE_ms_kids) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_kids packedKeygen 1357 420 15 CODE_ms_kids
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_hjoin_at : CodeAt Keygen.image Keygen.PC_CODE_ms_hjoin (unpack 32 15 CODE_ms_hjoin) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_hjoin packedKeygen 1357 435 15 CODE_ms_hjoin
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_htip_at : CodeAt Keygen.image Keygen.PC_CODE_ms_htip (unpack 32 24 CODE_ms_htip) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_htip packedKeygen 1357 450 24 CODE_ms_htip
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_append_at : CodeAt Keygen.image Keygen.PC_CODE_ms_append (unpack 32 14 CODE_ms_append) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_append packedKeygen 1357 474 14 CODE_ms_append
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_link_at : CodeAt Keygen.image Keygen.PC_CODE_ms_link (unpack 32 33 CODE_ms_link) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_link packedKeygen 1357 488 33 CODE_ms_link
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_mark_at : CodeAt Keygen.image Keygen.PC_CODE_ms_mark (unpack 32 28 CODE_ms_mark) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_mark packedKeygen 1357 521 28 CODE_ms_mark
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_twins_at : CodeAt Keygen.image Keygen.PC_CODE_ms_twins (unpack 32 78 CODE_ms_twins) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_twins packedKeygen 1357 549 78 CODE_ms_twins
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_pair_at : CodeAt Keygen.image Keygen.PC_CODE_ms_pair (unpack 32 10 CODE_ms_pair) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_pair packedKeygen 1357 627 10 CODE_ms_pair
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_next_pair_at : CodeAt Keygen.image Keygen.PC_CODE_ms_next_pair (unpack 32 18 CODE_ms_next_pair) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_next_pair packedKeygen 1357 637 18 CODE_ms_next_pair
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ms_read_at : CodeAt Keygen.image Keygen.PC_CODE_ms_read (unpack 32 30 CODE_ms_read) :=
  sectionAt Keygen.image Keygen.PC_CODE_ms_read packedKeygen 1357 655 30 CODE_ms_read
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_kg_prefix_at : CodeAt Keygen.image Keygen.PC_CODE_kg_prefix (unpack 32 12 CODE_kg_prefix) :=
  sectionAt Keygen.image Keygen.PC_CODE_kg_prefix packedKeygen 1357 685 12 CODE_kg_prefix
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_hout_nodem_at : CodeAt Keygen.image Keygen.PC_CODE_hout_nodem (unpack 32 13 CODE_hout_nodem) :=
  sectionAt Keygen.image Keygen.PC_CODE_hout_nodem packedKeygen 1357 697 13 CODE_hout_nodem
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_hash_merge_m_at : CodeAt Keygen.image Keygen.PC_CODE_hash_merge_m (unpack 32 20 CODE_hash_merge_m) :=
  sectionAt Keygen.image Keygen.PC_CODE_hash_merge_m packedKeygen 1357 710 20 CODE_hash_merge_m
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_run_chain_at : CodeAt Keygen.image Keygen.PC_CODE_run_chain (unpack 32 45 CODE_run_chain) :=
  sectionAt Keygen.image Keygen.PC_CODE_run_chain packedKeygen 1357 730 45 CODE_run_chain
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_kg_rodec_at : CodeAt Keygen.image Keygen.PC_CODE_kg_rodec (unpack 32 21 CODE_kg_rodec) :=
  sectionAt Keygen.image Keygen.PC_CODE_kg_rodec packedKeygen 1357 775 21 CODE_kg_rodec
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_mulmod_at : CodeAt Keygen.image Keygen.PC_CODE_mulmod (unpack 32 50 CODE_mulmod) :=
  sectionAt Keygen.image Keygen.PC_CODE_mulmod packedKeygen 1357 796 50 CODE_mulmod
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_coefs_at : CodeAt Keygen.image Keygen.PC_CODE_coefs (unpack 32 80 CODE_coefs) :=
  sectionAt Keygen.image Keygen.PC_CODE_coefs packedKeygen 1357 846 80 CODE_coefs
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_poly_at_at : CodeAt Keygen.image Keygen.PC_CODE_poly_at (unpack 32 21 CODE_poly_at) :=
  sectionAt Keygen.image Keygen.PC_CODE_poly_at packedKeygen 1357 926 21 CODE_poly_at
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_leaf_pos_at : CodeAt Keygen.image Keygen.PC_CODE_leaf_pos (unpack 32 7 CODE_leaf_pos) :=
  sectionAt Keygen.image Keygen.PC_CODE_leaf_pos packedKeygen 1357 947 7 CODE_leaf_pos
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ht_leaf_at : CodeAt Keygen.image Keygen.PC_CODE_ht_leaf (unpack 32 109 CODE_ht_leaf) :=
  sectionAt Keygen.image Keygen.PC_CODE_ht_leaf packedKeygen 1357 954 109 CODE_ht_leaf
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_ht_tree_at : CodeAt Keygen.image Keygen.PC_CODE_ht_tree (unpack 32 87 CODE_ht_tree) :=
  sectionAt Keygen.image Keygen.PC_CODE_ht_tree packedKeygen 1357 1063 87 CODE_ht_tree
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_fold_buf_at : CodeAt Keygen.image Keygen.PC_CODE_fold_buf (unpack 32 7 CODE_fold_buf) :=
  sectionAt Keygen.image Keygen.PC_CODE_fold_buf packedKeygen 1357 1150 7 CODE_fold_buf
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_run_fold_at : CodeAt Keygen.image Keygen.PC_CODE_run_fold (unpack 32 79 CODE_run_fold) :=
  sectionAt Keygen.image Keygen.PC_CODE_run_fold packedKeygen 1357 1157 79 CODE_run_fold
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_KG_fold_go_at : CodeAt Keygen.image Keygen.PC_CODE_KG_fold_go (unpack 32 1 CODE_KG_fold_go) :=
  sectionAt Keygen.image Keygen.PC_CODE_KG_fold_go packedKeygen 1357 1236 1 CODE_KG_fold_go
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_KG_dbl_at : CodeAt Keygen.image Keygen.PC_CODE_KG_dbl (unpack 32 36 CODE_KG_dbl) :=
  sectionAt Keygen.image Keygen.PC_CODE_KG_dbl packedKeygen 1357 1237 36 CODE_KG_dbl
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
theorem keygen_CODE_kg_root_at : CodeAt Keygen.image Keygen.PC_CODE_kg_root (unpack 32 84 CODE_kg_root) :=
  sectionAt Keygen.image Keygen.PC_CODE_kg_root packedKeygen 1357 1273 84 CODE_kg_root
    keygenCode rfl (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
theorem signCode : Sign.image.code = unpack 32 3322 packedSign := by
  have field : Alias29.Streams.fields.getD 4 0 = packedSign := rfl
  simp only [Sign.image, Sign.code, field]
theorem sign_CODE_sg_start_at : CodeAt Sign.image Sign.PC_CODE_sg_start (unpack 32 284 CODE_sg_start) :=
  sectionAt Sign.image Sign.PC_CODE_sg_start packedSign 3322 0 284 CODE_sg_start
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_SG_ms_far_at : CodeAt Sign.image Sign.PC_CODE_SG_ms_far (unpack 32 4 CODE_SG_ms_far) :=
  sectionAt Sign.image Sign.PC_CODE_SG_ms_far packedSign 3322 284 4 CODE_SG_ms_far
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_go_at : CodeAt Sign.image Sign.PC_CODE_ms_go (unpack 32 16 CODE_ms_go) :=
  sectionAt Sign.image Sign.PC_CODE_ms_go packedSign 3322 288 16 CODE_ms_go
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_search_at : CodeAt Sign.image Sign.PC_CODE_ms_search (unpack 32 361 CODE_ms_search) :=
  sectionAt Sign.image Sign.PC_CODE_ms_search packedSign 3322 304 361 CODE_ms_search
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_base_at : CodeAt Sign.image Sign.PC_CODE_ms_base (unpack 32 5 CODE_ms_base) :=
  sectionAt Sign.image Sign.PC_CODE_ms_base packedSign 3322 665 5 CODE_ms_base
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_kids_at : CodeAt Sign.image Sign.PC_CODE_ms_kids (unpack 32 15 CODE_ms_kids) :=
  sectionAt Sign.image Sign.PC_CODE_ms_kids packedSign 3322 670 15 CODE_ms_kids
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_hjoin_at : CodeAt Sign.image Sign.PC_CODE_ms_hjoin (unpack 32 15 CODE_ms_hjoin) :=
  sectionAt Sign.image Sign.PC_CODE_ms_hjoin packedSign 3322 685 15 CODE_ms_hjoin
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_htip_at : CodeAt Sign.image Sign.PC_CODE_ms_htip (unpack 32 24 CODE_ms_htip) :=
  sectionAt Sign.image Sign.PC_CODE_ms_htip packedSign 3322 700 24 CODE_ms_htip
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_append_at : CodeAt Sign.image Sign.PC_CODE_ms_append (unpack 32 14 CODE_ms_append) :=
  sectionAt Sign.image Sign.PC_CODE_ms_append packedSign 3322 724 14 CODE_ms_append
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_link_at : CodeAt Sign.image Sign.PC_CODE_ms_link (unpack 32 33 CODE_ms_link) :=
  sectionAt Sign.image Sign.PC_CODE_ms_link packedSign 3322 738 33 CODE_ms_link
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_mark_at : CodeAt Sign.image Sign.PC_CODE_ms_mark (unpack 32 28 CODE_ms_mark) :=
  sectionAt Sign.image Sign.PC_CODE_ms_mark packedSign 3322 771 28 CODE_ms_mark
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_twins_at : CodeAt Sign.image Sign.PC_CODE_ms_twins (unpack 32 78 CODE_ms_twins) :=
  sectionAt Sign.image Sign.PC_CODE_ms_twins packedSign 3322 799 78 CODE_ms_twins
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_pair_at : CodeAt Sign.image Sign.PC_CODE_ms_pair (unpack 32 10 CODE_ms_pair) :=
  sectionAt Sign.image Sign.PC_CODE_ms_pair packedSign 3322 877 10 CODE_ms_pair
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_next_pair_at : CodeAt Sign.image Sign.PC_CODE_ms_next_pair (unpack 32 18 CODE_ms_next_pair) :=
  sectionAt Sign.image Sign.PC_CODE_ms_next_pair packedSign 3322 887 18 CODE_ms_next_pair
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ms_read_at : CodeAt Sign.image Sign.PC_CODE_ms_read (unpack 32 30 CODE_ms_read) :=
  sectionAt Sign.image Sign.PC_CODE_ms_read packedSign 3322 905 30 CODE_ms_read
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_hout_node_c1_at : CodeAt Sign.image Sign.PC_CODE_hout_node_c1 (unpack 32 12 CODE_hout_node_c1) :=
  sectionAt Sign.image Sign.PC_CODE_hout_node_c1 packedSign 3322 935 12 CODE_hout_node_c1
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_hout_nodem_at : CodeAt Sign.image Sign.PC_CODE_hout_nodem (unpack 32 13 CODE_hout_nodem) :=
  sectionAt Sign.image Sign.PC_CODE_hout_nodem packedSign 3322 947 13 CODE_hout_nodem
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_hash_merge_m_at : CodeAt Sign.image Sign.PC_CODE_hash_merge_m (unpack 32 20 CODE_hash_merge_m) :=
  sectionAt Sign.image Sign.PC_CODE_hash_merge_m packedSign 3322 960 20 CODE_hash_merge_m
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_run_chain_at : CodeAt Sign.image Sign.PC_CODE_run_chain (unpack 32 45 CODE_run_chain) :=
  sectionAt Sign.image Sign.PC_CODE_run_chain packedSign 3322 980 45 CODE_run_chain
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_sg_mt_pad_at : CodeAt Sign.image Sign.PC_CODE_sg_mt_pad (unpack 32 21 CODE_sg_mt_pad) :=
  sectionAt Sign.image Sign.PC_CODE_sg_mt_pad packedSign 3322 1025 21 CODE_sg_mt_pad
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_mulmod_at : CodeAt Sign.image Sign.PC_CODE_mulmod (unpack 32 50 CODE_mulmod) :=
  sectionAt Sign.image Sign.PC_CODE_mulmod packedSign 3322 1046 50 CODE_mulmod
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_coefs_at : CodeAt Sign.image Sign.PC_CODE_coefs (unpack 32 80 CODE_coefs) :=
  sectionAt Sign.image Sign.PC_CODE_coefs packedSign 3322 1096 80 CODE_coefs
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_poly_at_at : CodeAt Sign.image Sign.PC_CODE_poly_at (unpack 32 21 CODE_poly_at) :=
  sectionAt Sign.image Sign.PC_CODE_poly_at packedSign 3322 1176 21 CODE_poly_at
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_leaf_pos_at : CodeAt Sign.image Sign.PC_CODE_leaf_pos (unpack 32 7 CODE_leaf_pos) :=
  sectionAt Sign.image Sign.PC_CODE_leaf_pos packedSign 3322 1197 7 CODE_leaf_pos
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_SG_ht_leaf_at : CodeAt Sign.image Sign.PC_CODE_SG_ht_leaf (unpack 32 109 CODE_SG_ht_leaf) :=
  sectionAt Sign.image Sign.PC_CODE_SG_ht_leaf packedSign 3322 1204 109 CODE_SG_ht_leaf
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ht_tree_at : CodeAt Sign.image Sign.PC_CODE_ht_tree (unpack 32 87 CODE_ht_tree) :=
  sectionAt Sign.image Sign.PC_CODE_ht_tree packedSign 3322 1313 87 CODE_ht_tree
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_sg_ro_pad_at : CodeAt Sign.image Sign.PC_CODE_sg_ro_pad (unpack 32 25 CODE_sg_ro_pad) :=
  sectionAt Sign.image Sign.PC_CODE_sg_ro_pad packedSign 3322 1400 25 CODE_sg_ro_pad
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_divmod_128_64_at : CodeAt Sign.image Sign.PC_CODE_divmod_128_64 (unpack 32 18 CODE_divmod_128_64) :=
  sectionAt Sign.image Sign.PC_CODE_divmod_128_64 packedSign 3322 1425 18 CODE_divmod_128_64
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_check_hmsg_at : CodeAt Sign.image Sign.PC_CODE_check_hmsg (unpack 32 94 CODE_check_hmsg) :=
  sectionAt Sign.image Sign.PC_CODE_check_hmsg packedSign 3322 1443 94 CODE_check_hmsg
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_decode_hmsg_fields_at : CodeAt Sign.image Sign.PC_CODE_decode_hmsg_fields (unpack 32 283 CODE_decode_hmsg_fields) :=
  sectionAt Sign.image Sign.PC_CODE_decode_hmsg_fields packedSign 3322 1537 283 CODE_decode_hmsg_fields
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_build_dp0_only_at : CodeAt Sign.image Sign.PC_CODE_build_dp0_only (unpack 32 47 CODE_build_dp0_only) :=
  sectionAt Sign.image Sign.PC_CODE_build_dp0_only packedSign 3322 1820 47 CODE_build_dp0_only
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_unrank_wots_at : CodeAt Sign.image Sign.PC_CODE_unrank_wots (unpack 32 53 CODE_unrank_wots) :=
  sectionAt Sign.image Sign.PC_CODE_unrank_wots packedSign 3322 1867 53 CODE_unrank_wots
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_unrank_half_at : CodeAt Sign.image Sign.PC_CODE_unrank_half (unpack 32 15 CODE_unrank_half) :=
  sectionAt Sign.image Sign.PC_CODE_unrank_half packedSign 3322 1920 15 CODE_unrank_half
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_store_le_bytes_at : CodeAt Sign.image Sign.PC_CODE_store_le_bytes (unpack 32 6 CODE_store_le_bytes) :=
  sectionAt Sign.image Sign.PC_CODE_store_le_bytes packedSign 3322 1935 6 CODE_store_le_bytes
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_muladd_limbs32_at : CodeAt Sign.image Sign.PC_CODE_muladd_limbs32 (unpack 32 15 CODE_muladd_limbs32) :=
  sectionAt Sign.image Sign.PC_CODE_muladd_limbs32 packedSign 3322 1941 15 CODE_muladd_limbs32
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_bgs_sign_at : CodeAt Sign.image Sign.PC_CODE_bgs_sign (unpack 32 270 CODE_bgs_sign) :=
  sectionAt Sign.image Sign.PC_CODE_bgs_sign packedSign 3322 1956 270 CODE_bgs_sign
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_sg_pad_at : CodeAt Sign.image Sign.PC_CODE_sg_pad (unpack 32 60 CODE_sg_pad) :=
  sectionAt Sign.image Sign.PC_CODE_sg_pad packedSign 3322 2226 60 CODE_sg_pad
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_restore_at : CodeAt Sign.image Sign.PC_CODE_restore (unpack 32 15 CODE_restore) :=
  sectionAt Sign.image Sign.PC_CODE_restore packedSign 3322 2286 15 CODE_restore
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ht_open3_at : CodeAt Sign.image Sign.PC_CODE_ht_open3 (unpack 32 9 CODE_ht_open3) :=
  sectionAt Sign.image Sign.PC_CODE_ht_open3 packedSign 3322 2301 9 CODE_ht_open3
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_open_pad_at : CodeAt Sign.image Sign.PC_CODE_open_pad (unpack 32 36 CODE_open_pad) :=
  sectionAt Sign.image Sign.PC_CODE_open_pad packedSign 3322 2310 36 CODE_open_pad
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_ht_sign_at : CodeAt Sign.image Sign.PC_CODE_ht_sign (unpack 32 245 CODE_ht_sign) :=
  sectionAt Sign.image Sign.PC_CODE_ht_sign packedSign 3322 2346 245 CODE_ht_sign
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_hs_path_at : CodeAt Sign.image Sign.PC_CODE_hs_path (unpack 32 23 CODE_hs_path) :=
  sectionAt Sign.image Sign.PC_CODE_hs_path packedSign 3322 2591 23 CODE_hs_path
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_hs_pad_at : CodeAt Sign.image Sign.PC_CODE_hs_pad (unpack 32 5 CODE_hs_pad) :=
  sectionAt Sign.image Sign.PC_CODE_hs_pad packedSign 3322 2614 5 CODE_hs_pad
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_pack_sig_at : CodeAt Sign.image Sign.PC_CODE_pack_sig (unpack 32 242 CODE_pack_sig) :=
  sectionAt Sign.image Sign.PC_CODE_pack_sig packedSign 3322 2619 242 CODE_pack_sig
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_fold_buf_at : CodeAt Sign.image Sign.PC_CODE_fold_buf (unpack 32 7 CODE_fold_buf) :=
  sectionAt Sign.image Sign.PC_CODE_fold_buf packedSign 3322 2861 7 CODE_fold_buf
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_run_fold_at : CodeAt Sign.image Sign.PC_CODE_run_fold (unpack 32 79 CODE_run_fold) :=
  sectionAt Sign.image Sign.PC_CODE_run_fold packedSign 3322 2868 79 CODE_run_fold
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_SG_fold_go_at : CodeAt Sign.image Sign.PC_CODE_SG_fold_go (unpack 32 1 CODE_SG_fold_go) :=
  sectionAt Sign.image Sign.PC_CODE_SG_fold_go packedSign 3322 2947 1 CODE_SG_fold_go
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_salt_tail_at : CodeAt Sign.image Sign.PC_CODE_salt_tail (unpack 32 13 CODE_salt_tail) :=
  sectionAt Sign.image Sign.PC_CODE_salt_tail packedSign 3322 2948 13 CODE_salt_tail
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_u1_offers_at : CodeAt Sign.image Sign.PC_CODE_u1_offers (unpack 32 43 CODE_u1_offers) :=
  sectionAt Sign.image Sign.PC_CODE_u1_offers packedSign 3322 2961 43 CODE_u1_offers
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_u_stop_at : CodeAt Sign.image Sign.PC_CODE_u_stop (unpack 32 18 CODE_u_stop) :=
  sectionAt Sign.image Sign.PC_CODE_u_stop packedSign 3322 3004 18 CODE_u_stop
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_u_offer_at : CodeAt Sign.image Sign.PC_CODE_u_offer (unpack 32 34 CODE_u_offer) :=
  sectionAt Sign.image Sign.PC_CODE_u_offer packedSign 3322 3022 34 CODE_u_offer
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_u_word_at : CodeAt Sign.image Sign.PC_CODE_u_word (unpack 32 27 CODE_u_word) :=
  sectionAt Sign.image Sign.PC_CODE_u_word packedSign 3322 3056 27 CODE_u_word
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_u_hit_at : CodeAt Sign.image Sign.PC_CODE_u_hit (unpack 32 24 CODE_u_hit) :=
  sectionAt Sign.image Sign.PC_CODE_u_hit packedSign 3322 3083 24 CODE_u_hit
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_u2_root_at : CodeAt Sign.image Sign.PC_CODE_u2_root (unpack 32 67 CODE_u2_root) :=
  sectionAt Sign.image Sign.PC_CODE_u2_root packedSign 3322 3107 67 CODE_u2_root
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_hs_again_at : CodeAt Sign.image Sign.PC_CODE_hs_again (unpack 32 23 CODE_hs_again) :=
  sectionAt Sign.image Sign.PC_CODE_hs_again packedSign 3322 3174 23 CODE_hs_again
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_hs_pre0_at : CodeAt Sign.image Sign.PC_CODE_hs_pre0 (unpack 32 55 CODE_hs_pre0) :=
  sectionAt Sign.image Sign.PC_CODE_hs_pre0 packedSign 3322 3197 55 CODE_hs_pre0
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_fold_ok_at : CodeAt Sign.image Sign.PC_CODE_fold_ok (unpack 32 27 CODE_fold_ok) :=
  sectionAt Sign.image Sign.PC_CODE_fold_ok packedSign 3322 3252 27 CODE_fold_ok
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem sign_CODE_SG_dbl_at : CodeAt Sign.image Sign.PC_CODE_SG_dbl (unpack 32 43 CODE_SG_dbl) :=
  sectionAt Sign.image Sign.PC_CODE_SG_dbl packedSign 3322 3279 43 CODE_SG_dbl
    signCode rfl (by decide) (by decide) (by decide +kernel)
theorem verifyCode : Verify.image.code = unpack 32 1843 packedVerify := by
  have field : Alias29.Streams.fields.getD 5 0 = packedVerify := rfl
  simp only [Verify.image, Verify.code, field]
theorem verify_CODE_vf_start_at : CodeAt Verify.image Verify.PC_CODE_vf_start (unpack 32 100 CODE_vf_start) :=
  sectionAt Verify.image Verify.PC_CODE_vf_start packedVerify 1843 0 100 CODE_vf_start
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_hout_node_c1_at : CodeAt Verify.image Verify.PC_CODE_hout_node_c1 (unpack 32 12 CODE_hout_node_c1) :=
  sectionAt Verify.image Verify.PC_CODE_hout_node_c1 packedVerify 1843 100 12 CODE_hout_node_c1
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_hout_nodem_at : CodeAt Verify.image Verify.PC_CODE_hout_nodem (unpack 32 13 CODE_hout_nodem) :=
  sectionAt Verify.image Verify.PC_CODE_hout_nodem packedVerify 1843 112 13 CODE_hout_nodem
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_hash_merge_m_at : CodeAt Verify.image Verify.PC_CODE_hash_merge_m (unpack 32 20 CODE_hash_merge_m) :=
  sectionAt Verify.image Verify.PC_CODE_hash_merge_m packedVerify 1843 125 20 CODE_hash_merge_m
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_run_chain_at : CodeAt Verify.image Verify.PC_CODE_run_chain (unpack 32 45 CODE_run_chain) :=
  sectionAt Verify.image Verify.PC_CODE_run_chain packedVerify 1843 145 45 CODE_run_chain
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_leaf_pos_at : CodeAt Verify.image Verify.PC_CODE_leaf_pos (unpack 32 7 CODE_leaf_pos) :=
  sectionAt Verify.image Verify.PC_CODE_leaf_pos packedVerify 1843 190 7 CODE_leaf_pos
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_divmod_144_nhtx_at : CodeAt Verify.image Verify.PC_CODE_divmod_144_nhtx (unpack 32 25 CODE_divmod_144_nhtx) :=
  sectionAt Verify.image Verify.PC_CODE_divmod_144_nhtx packedVerify 1843 197 25 CODE_divmod_144_nhtx
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_divmod_128_64_at : CodeAt Verify.image Verify.PC_CODE_divmod_128_64 (unpack 32 18 CODE_divmod_128_64) :=
  sectionAt Verify.image Verify.PC_CODE_divmod_128_64 packedVerify 1843 222 18 CODE_divmod_128_64
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_check_hmsg_at : CodeAt Verify.image Verify.PC_CODE_check_hmsg (unpack 32 94 CODE_check_hmsg) :=
  sectionAt Verify.image Verify.PC_CODE_check_hmsg packedVerify 1843 240 94 CODE_check_hmsg
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_decode_hmsg_fields_at : CodeAt Verify.image Verify.PC_CODE_decode_hmsg_fields (unpack 32 283 CODE_decode_hmsg_fields) :=
  sectionAt Verify.image Verify.PC_CODE_decode_hmsg_fields packedVerify 1843 334 283 CODE_decode_hmsg_fields
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_build_dp0_only_at : CodeAt Verify.image Verify.PC_CODE_build_dp0_only (unpack 32 47 CODE_build_dp0_only) :=
  sectionAt Verify.image Verify.PC_CODE_build_dp0_only packedVerify 1843 617 47 CODE_build_dp0_only
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_unrank_wots_at : CodeAt Verify.image Verify.PC_CODE_unrank_wots (unpack 32 53 CODE_unrank_wots) :=
  sectionAt Verify.image Verify.PC_CODE_unrank_wots packedVerify 1843 664 53 CODE_unrank_wots
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_unrank_half_at : CodeAt Verify.image Verify.PC_CODE_unrank_half (unpack 32 15 CODE_unrank_half) :=
  sectionAt Verify.image Verify.PC_CODE_unrank_half packedVerify 1843 717 15 CODE_unrank_half
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_load_le_bytes_at : CodeAt Verify.image Verify.PC_CODE_load_le_bytes (unpack 32 11 CODE_load_le_bytes) :=
  sectionAt Verify.image Verify.PC_CODE_load_le_bytes packedVerify 1843 732 11 CODE_load_le_bytes
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_load_le_15_at : CodeAt Verify.image Verify.PC_CODE_load_le_15 (unpack 32 43 CODE_load_le_15) :=
  sectionAt Verify.image Verify.PC_CODE_load_le_15 packedVerify 1843 743 43 CODE_load_le_15
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_divmod_limbs32_at : CodeAt Verify.image Verify.PC_CODE_divmod_limbs32 (unpack 32 16 CODE_divmod_limbs32) :=
  sectionAt Verify.image Verify.PC_CODE_divmod_limbs32 packedVerify 1843 786 16 CODE_divmod_limbs32
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_unpack_sig_at : CodeAt Verify.image Verify.PC_CODE_unpack_sig (unpack 32 170 CODE_unpack_sig) :=
  sectionAt Verify.image Verify.PC_CODE_unpack_sig packedVerify 1843 802 170 CODE_unpack_sig
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_bgs_verify_at : CodeAt Verify.image Verify.PC_CODE_bgs_verify (unpack 32 279 CODE_bgs_verify) :=
  sectionAt Verify.image Verify.PC_CODE_bgs_verify packedVerify 1843 972 279 CODE_bgs_verify
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_ht_verify_at : CodeAt Verify.image Verify.PC_CODE_ht_verify (unpack 32 244 CODE_ht_verify) :=
  sectionAt Verify.image Verify.PC_CODE_ht_verify packedVerify 1843 1251 244 CODE_ht_verify
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_path_slots_at : CodeAt Verify.image Verify.PC_CODE_path_slots (unpack 32 58 CODE_path_slots) :=
  sectionAt Verify.image Verify.PC_CODE_path_slots packedVerify 1843 1495 58 CODE_path_slots
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_fold_buf_at : CodeAt Verify.image Verify.PC_CODE_fold_buf (unpack 32 7 CODE_fold_buf) :=
  sectionAt Verify.image Verify.PC_CODE_fold_buf packedVerify 1843 1553 7 CODE_fold_buf
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_run_fold_at : CodeAt Verify.image Verify.PC_CODE_run_fold (unpack 32 79 CODE_run_fold) :=
  sectionAt Verify.image Verify.PC_CODE_run_fold packedVerify 1843 1560 79 CODE_run_fold
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_fold_go_at : CodeAt Verify.image Verify.PC_CODE_fold_go (unpack 32 1 CODE_fold_go) :=
  sectionAt Verify.image Verify.PC_CODE_fold_go packedVerify 1843 1639 1 CODE_fold_go
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_fold_ok_pad_at : CodeAt Verify.image Verify.PC_CODE_fold_ok_pad (unpack 32 8 CODE_fold_ok_pad) :=
  sectionAt Verify.image Verify.PC_CODE_fold_ok_pad packedVerify 1843 1640 8 CODE_fold_ok_pad
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_spare_bit_at : CodeAt Verify.image Verify.PC_CODE_spare_bit (unpack 32 6 CODE_spare_bit) :=
  sectionAt Verify.image Verify.PC_CODE_spare_bit packedVerify 1843 1648 6 CODE_spare_bit
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_fold_ok_at : CodeAt Verify.image Verify.PC_CODE_fold_ok (unpack 32 27 CODE_fold_ok) :=
  sectionAt Verify.image Verify.PC_CODE_fold_ok packedVerify 1843 1654 27 CODE_fold_ok
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_dbl_stub_at : CodeAt Verify.image Verify.PC_CODE_dbl_stub (unpack 32 39 CODE_dbl_stub) :=
  sectionAt Verify.image Verify.PC_CODE_dbl_stub packedVerify 1843 1681 39 CODE_dbl_stub
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_vf_root_at : CodeAt Verify.image Verify.PC_CODE_vf_root (unpack 32 3 CODE_vf_root) :=
  sectionAt Verify.image Verify.PC_CODE_vf_root packedVerify 1843 1720 3 CODE_vf_root
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_vf_packed_at : CodeAt Verify.image Verify.PC_CODE_vf_packed (unpack 32 83 CODE_vf_packed) :=
  sectionAt Verify.image Verify.PC_CODE_vf_packed packedVerify 1843 1723 83 CODE_vf_packed
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
theorem verify_CODE_vf_join_at : CodeAt Verify.image Verify.PC_CODE_vf_join (unpack 32 37 CODE_vf_join) :=
  sectionAt Verify.image Verify.PC_CODE_vf_join packedVerify 1843 1806 37 CODE_vf_join
    verifyCode rfl (by decide) (by decide) (by decide +kernel)
#print axioms sign_CODE_check_hmsg_at
#print axioms verify_CODE_check_hmsg_at
#print axioms repack
#print axioms keygenCode
#print axioms signCode
#print axioms verifyCode
#print axioms keygen_CODE_kg_start_at
#print axioms keygen_CODE_kg_patch_tail_at
#print axioms keygen_CODE_ms_go_at
#print axioms keygen_CODE_ms_search_at
#print axioms keygen_CODE_ms_base_at
#print axioms keygen_CODE_ms_kids_at
#print axioms keygen_CODE_ms_hjoin_at
#print axioms keygen_CODE_ms_htip_at
#print axioms keygen_CODE_ms_append_at
#print axioms keygen_CODE_ms_link_at
#print axioms keygen_CODE_ms_mark_at
#print axioms keygen_CODE_ms_twins_at
#print axioms keygen_CODE_ms_pair_at
#print axioms keygen_CODE_ms_next_pair_at
#print axioms keygen_CODE_ms_read_at
#print axioms keygen_CODE_kg_prefix_at
#print axioms keygen_CODE_hout_nodem_at
#print axioms keygen_CODE_hash_merge_m_at
#print axioms keygen_CODE_run_chain_at
#print axioms keygen_CODE_kg_rodec_at
#print axioms keygen_CODE_mulmod_at
#print axioms keygen_CODE_coefs_at
#print axioms keygen_CODE_poly_at_at
#print axioms keygen_CODE_leaf_pos_at
#print axioms keygen_CODE_ht_leaf_at
#print axioms keygen_CODE_ht_tree_at
#print axioms keygen_CODE_fold_buf_at
#print axioms keygen_CODE_run_fold_at
#print axioms keygen_CODE_KG_fold_go_at
#print axioms keygen_CODE_KG_dbl_at
#print axioms keygen_CODE_kg_root_at
#print axioms sign_CODE_sg_start_at
#print axioms sign_CODE_SG_ms_far_at
#print axioms sign_CODE_ms_go_at
#print axioms sign_CODE_ms_search_at
#print axioms sign_CODE_ms_base_at
#print axioms sign_CODE_ms_kids_at
#print axioms sign_CODE_ms_hjoin_at
#print axioms sign_CODE_ms_htip_at
#print axioms sign_CODE_ms_append_at
#print axioms sign_CODE_ms_link_at
#print axioms sign_CODE_ms_mark_at
#print axioms sign_CODE_ms_twins_at
#print axioms sign_CODE_ms_pair_at
#print axioms sign_CODE_ms_next_pair_at
#print axioms sign_CODE_ms_read_at
#print axioms sign_CODE_hout_node_c1_at
#print axioms sign_CODE_hout_nodem_at
#print axioms sign_CODE_hash_merge_m_at
#print axioms sign_CODE_run_chain_at
#print axioms sign_CODE_sg_mt_pad_at
#print axioms sign_CODE_mulmod_at
#print axioms sign_CODE_coefs_at
#print axioms sign_CODE_poly_at_at
#print axioms sign_CODE_leaf_pos_at
#print axioms sign_CODE_SG_ht_leaf_at
#print axioms sign_CODE_ht_tree_at
#print axioms sign_CODE_sg_ro_pad_at
#print axioms sign_CODE_divmod_128_64_at
#print axioms sign_CODE_decode_hmsg_fields_at
#print axioms sign_CODE_build_dp0_only_at
#print axioms sign_CODE_unrank_wots_at
#print axioms sign_CODE_unrank_half_at
#print axioms sign_CODE_store_le_bytes_at
#print axioms sign_CODE_muladd_limbs32_at
#print axioms sign_CODE_bgs_sign_at
#print axioms sign_CODE_sg_pad_at
#print axioms sign_CODE_restore_at
#print axioms sign_CODE_ht_open3_at
#print axioms sign_CODE_open_pad_at
#print axioms sign_CODE_ht_sign_at
#print axioms sign_CODE_hs_path_at
#print axioms sign_CODE_hs_pad_at
#print axioms sign_CODE_pack_sig_at
#print axioms sign_CODE_fold_buf_at
#print axioms sign_CODE_run_fold_at
#print axioms sign_CODE_SG_fold_go_at
#print axioms sign_CODE_salt_tail_at
#print axioms sign_CODE_u1_offers_at
#print axioms sign_CODE_u_stop_at
#print axioms sign_CODE_u_offer_at
#print axioms sign_CODE_u_word_at
#print axioms sign_CODE_u_hit_at
#print axioms sign_CODE_u2_root_at
#print axioms sign_CODE_hs_again_at
#print axioms sign_CODE_hs_pre0_at
#print axioms sign_CODE_fold_ok_at
#print axioms sign_CODE_SG_dbl_at
#print axioms verify_CODE_vf_start_at
#print axioms verify_CODE_hout_node_c1_at
#print axioms verify_CODE_hout_nodem_at
#print axioms verify_CODE_hash_merge_m_at
#print axioms verify_CODE_run_chain_at
#print axioms verify_CODE_leaf_pos_at
#print axioms verify_CODE_divmod_144_nhtx_at
#print axioms verify_CODE_divmod_128_64_at
#print axioms verify_CODE_decode_hmsg_fields_at
#print axioms verify_CODE_build_dp0_only_at
#print axioms verify_CODE_unrank_wots_at
#print axioms verify_CODE_unrank_half_at
#print axioms verify_CODE_load_le_bytes_at
#print axioms verify_CODE_load_le_15_at
#print axioms verify_CODE_divmod_limbs32_at
#print axioms verify_CODE_unpack_sig_at
#print axioms verify_CODE_bgs_verify_at
#print axioms verify_CODE_ht_verify_at
#print axioms verify_CODE_path_slots_at
#print axioms verify_CODE_fold_buf_at
#print axioms verify_CODE_run_fold_at
#print axioms verify_CODE_fold_go_at
#print axioms verify_CODE_fold_ok_pad_at
#print axioms verify_CODE_spare_bit_at
#print axioms verify_CODE_fold_ok_at
#print axioms verify_CODE_dbl_stub_at
#print axioms verify_CODE_vf_root_at
#print axioms verify_CODE_vf_packed_at
#print axioms verify_CODE_vf_join_at
end Alias29.Images.Sections
