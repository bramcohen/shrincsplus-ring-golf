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

def packedKeygen : Nat := Alias29.Streams.fields.getD 3 0
def packedSign : Nat := Alias29.Streams.fields.getD 4 0
def packedVerify : Nat := Alias29.Streams.fields.getD 5 0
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
  simp only [Keygen.image,Keygen.code,packedKeygen]
private theorem kg (o : Nat) {pc : Word} {n data : Nat} (hp : pc.toNat = 4096 + 4 * o := by rfl) (hn : o + n ≤ 1357 := by decide) (hl : 4096 + 4 * 1357 < 2^64 := by decide) (hs : slice packedKeygen o n = data := by decide +kernel) : CodeAt Keygen.image pc (unpack 32 n data) := sectionAt Keygen.image pc packedKeygen 1357 o n data keygenCode hp hn hl hs
theorem keygen_CODE_kg_start_at : CodeAt Keygen.image Keygen.PC_CODE_kg_start (unpack 32 34 CODE_kg_start) := kg 0
theorem keygen_CODE_kg_patch_tail_at : CodeAt Keygen.image Keygen.PC_CODE_kg_patch_tail (unpack 32 4 CODE_kg_patch_tail) := kg 34
theorem keygen_CODE_ms_go_at : CodeAt Keygen.image Keygen.PC_CODE_ms_go (unpack 32 16 CODE_ms_go) := kg 38
theorem keygen_CODE_ms_search_at : CodeAt Keygen.image Keygen.PC_CODE_ms_search (unpack 32 361 CODE_ms_search) := kg 54
theorem keygen_CODE_ms_base_at : CodeAt Keygen.image Keygen.PC_CODE_ms_base (unpack 32 5 CODE_ms_base) := kg 415
theorem keygen_CODE_ms_kids_at : CodeAt Keygen.image Keygen.PC_CODE_ms_kids (unpack 32 15 CODE_ms_kids) := kg 420
theorem keygen_CODE_ms_hjoin_at : CodeAt Keygen.image Keygen.PC_CODE_ms_hjoin (unpack 32 15 CODE_ms_hjoin) := kg 435
theorem keygen_CODE_ms_htip_at : CodeAt Keygen.image Keygen.PC_CODE_ms_htip (unpack 32 24 CODE_ms_htip) := kg 450
theorem keygen_CODE_ms_append_at : CodeAt Keygen.image Keygen.PC_CODE_ms_append (unpack 32 14 CODE_ms_append) := kg 474
theorem keygen_CODE_ms_link_at : CodeAt Keygen.image Keygen.PC_CODE_ms_link (unpack 32 33 CODE_ms_link) := kg 488
theorem keygen_CODE_ms_mark_at : CodeAt Keygen.image Keygen.PC_CODE_ms_mark (unpack 32 28 CODE_ms_mark) := kg 521
theorem keygen_CODE_ms_twins_at : CodeAt Keygen.image Keygen.PC_CODE_ms_twins (unpack 32 78 CODE_ms_twins) := kg 549
theorem keygen_CODE_ms_pair_at : CodeAt Keygen.image Keygen.PC_CODE_ms_pair (unpack 32 10 CODE_ms_pair) := kg 627
theorem keygen_CODE_ms_next_pair_at : CodeAt Keygen.image Keygen.PC_CODE_ms_next_pair (unpack 32 18 CODE_ms_next_pair) := kg 637
theorem keygen_CODE_ms_read_at : CodeAt Keygen.image Keygen.PC_CODE_ms_read (unpack 32 30 CODE_ms_read) := kg 655
theorem keygen_CODE_kg_prefix_at : CodeAt Keygen.image Keygen.PC_CODE_kg_prefix (unpack 32 12 CODE_kg_prefix) := kg 685
theorem keygen_CODE_hout_nodem_at : CodeAt Keygen.image Keygen.PC_CODE_hout_nodem (unpack 32 13 CODE_hout_nodem) := kg 697
theorem keygen_CODE_hash_merge_m_at : CodeAt Keygen.image Keygen.PC_CODE_hash_merge_m (unpack 32 20 CODE_hash_merge_m) := kg 710
theorem keygen_CODE_run_chain_at : CodeAt Keygen.image Keygen.PC_CODE_run_chain (unpack 32 45 CODE_run_chain) := kg 730
theorem keygen_CODE_kg_rodec_at : CodeAt Keygen.image Keygen.PC_CODE_kg_rodec (unpack 32 21 CODE_kg_rodec) := kg 775
theorem keygen_CODE_mulmod_at : CodeAt Keygen.image Keygen.PC_CODE_mulmod (unpack 32 50 CODE_mulmod) := kg 796
theorem keygen_CODE_coefs_at : CodeAt Keygen.image Keygen.PC_CODE_coefs (unpack 32 80 CODE_coefs) := kg 846
theorem keygen_CODE_poly_at_at : CodeAt Keygen.image Keygen.PC_CODE_poly_at (unpack 32 21 CODE_poly_at) := kg 926
theorem keygen_CODE_leaf_pos_at : CodeAt Keygen.image Keygen.PC_CODE_leaf_pos (unpack 32 7 CODE_leaf_pos) := kg 947
theorem keygen_CODE_ht_leaf_at : CodeAt Keygen.image Keygen.PC_CODE_ht_leaf (unpack 32 109 CODE_ht_leaf) := kg 954
theorem keygen_CODE_ht_tree_at : CodeAt Keygen.image Keygen.PC_CODE_ht_tree (unpack 32 87 CODE_ht_tree) := kg 1063
theorem keygen_CODE_fold_buf_at : CodeAt Keygen.image Keygen.PC_CODE_fold_buf (unpack 32 7 CODE_fold_buf) := kg 1150
theorem keygen_CODE_run_fold_at : CodeAt Keygen.image Keygen.PC_CODE_run_fold (unpack 32 79 CODE_run_fold) := kg 1157
theorem keygen_CODE_KG_fold_go_at : CodeAt Keygen.image Keygen.PC_CODE_KG_fold_go (unpack 32 1 CODE_KG_fold_go) := kg 1236
theorem keygen_CODE_KG_dbl_at : CodeAt Keygen.image Keygen.PC_CODE_KG_dbl (unpack 32 36 CODE_KG_dbl) := kg 1237
theorem keygen_CODE_kg_root_at : CodeAt Keygen.image Keygen.PC_CODE_kg_root (unpack 32 84 CODE_kg_root) := kg 1273
theorem signCode : Sign.image.code = unpack 32 3322 packedSign := by
  simp only [Sign.image,Sign.code,packedSign]
private theorem sg (o : Nat) {pc : Word} {n data : Nat} (hp : pc.toNat = 4096 + 4 * o := by rfl) (hn : o + n ≤ 3322 := by decide) (hl : 4096 + 4 * 3322 < 2^64 := by decide) (hs : slice packedSign o n = data := by decide +kernel) : CodeAt Sign.image pc (unpack 32 n data) := sectionAt Sign.image pc packedSign 3322 o n data signCode hp hn hl hs
theorem sign_CODE_sg_start_at : CodeAt Sign.image Sign.PC_CODE_sg_start (unpack 32 284 CODE_sg_start) := sg 0
theorem sign_CODE_SG_ms_far_at : CodeAt Sign.image Sign.PC_CODE_SG_ms_far (unpack 32 4 CODE_SG_ms_far) := sg 284
theorem sign_CODE_ms_go_at : CodeAt Sign.image Sign.PC_CODE_ms_go (unpack 32 16 CODE_ms_go) := sg 288
theorem sign_CODE_ms_search_at : CodeAt Sign.image Sign.PC_CODE_ms_search (unpack 32 361 CODE_ms_search) := sg 304
theorem sign_CODE_ms_base_at : CodeAt Sign.image Sign.PC_CODE_ms_base (unpack 32 5 CODE_ms_base) := sg 665
theorem sign_CODE_ms_kids_at : CodeAt Sign.image Sign.PC_CODE_ms_kids (unpack 32 15 CODE_ms_kids) := sg 670
theorem sign_CODE_ms_hjoin_at : CodeAt Sign.image Sign.PC_CODE_ms_hjoin (unpack 32 15 CODE_ms_hjoin) := sg 685
theorem sign_CODE_ms_htip_at : CodeAt Sign.image Sign.PC_CODE_ms_htip (unpack 32 24 CODE_ms_htip) := sg 700
theorem sign_CODE_ms_append_at : CodeAt Sign.image Sign.PC_CODE_ms_append (unpack 32 14 CODE_ms_append) := sg 724
theorem sign_CODE_ms_link_at : CodeAt Sign.image Sign.PC_CODE_ms_link (unpack 32 33 CODE_ms_link) := sg 738
theorem sign_CODE_ms_mark_at : CodeAt Sign.image Sign.PC_CODE_ms_mark (unpack 32 28 CODE_ms_mark) := sg 771
theorem sign_CODE_ms_twins_at : CodeAt Sign.image Sign.PC_CODE_ms_twins (unpack 32 78 CODE_ms_twins) := sg 799
theorem sign_CODE_ms_pair_at : CodeAt Sign.image Sign.PC_CODE_ms_pair (unpack 32 10 CODE_ms_pair) := sg 877
theorem sign_CODE_ms_next_pair_at : CodeAt Sign.image Sign.PC_CODE_ms_next_pair (unpack 32 18 CODE_ms_next_pair) := sg 887
theorem sign_CODE_ms_read_at : CodeAt Sign.image Sign.PC_CODE_ms_read (unpack 32 30 CODE_ms_read) := sg 905
theorem sign_CODE_hout_node_c1_at : CodeAt Sign.image Sign.PC_CODE_hout_node_c1 (unpack 32 12 CODE_hout_node_c1) := sg 935
theorem sign_CODE_hout_nodem_at : CodeAt Sign.image Sign.PC_CODE_hout_nodem (unpack 32 13 CODE_hout_nodem) := sg 947
theorem sign_CODE_hash_merge_m_at : CodeAt Sign.image Sign.PC_CODE_hash_merge_m (unpack 32 20 CODE_hash_merge_m) := sg 960
theorem sign_CODE_run_chain_at : CodeAt Sign.image Sign.PC_CODE_run_chain (unpack 32 45 CODE_run_chain) := sg 980
theorem sign_CODE_sg_mt_pad_at : CodeAt Sign.image Sign.PC_CODE_sg_mt_pad (unpack 32 21 CODE_sg_mt_pad) := sg 1025
theorem sign_CODE_mulmod_at : CodeAt Sign.image Sign.PC_CODE_mulmod (unpack 32 50 CODE_mulmod) := sg 1046
theorem sign_CODE_coefs_at : CodeAt Sign.image Sign.PC_CODE_coefs (unpack 32 80 CODE_coefs) := sg 1096
theorem sign_CODE_poly_at_at : CodeAt Sign.image Sign.PC_CODE_poly_at (unpack 32 21 CODE_poly_at) := sg 1176
theorem sign_CODE_leaf_pos_at : CodeAt Sign.image Sign.PC_CODE_leaf_pos (unpack 32 7 CODE_leaf_pos) := sg 1197
theorem sign_CODE_SG_ht_leaf_at : CodeAt Sign.image Sign.PC_CODE_SG_ht_leaf (unpack 32 109 CODE_SG_ht_leaf) := sg 1204
theorem sign_CODE_ht_tree_at : CodeAt Sign.image Sign.PC_CODE_ht_tree (unpack 32 87 CODE_ht_tree) := sg 1313
theorem sign_CODE_sg_ro_pad_at : CodeAt Sign.image Sign.PC_CODE_sg_ro_pad (unpack 32 25 CODE_sg_ro_pad) := sg 1400
theorem sign_CODE_divmod_128_64_at : CodeAt Sign.image Sign.PC_CODE_divmod_128_64 (unpack 32 18 CODE_divmod_128_64) := sg 1425
theorem sign_CODE_check_hmsg_at : CodeAt Sign.image Sign.PC_CODE_check_hmsg (unpack 32 94 CODE_check_hmsg) := sg 1443
theorem sign_CODE_decode_hmsg_fields_at : CodeAt Sign.image Sign.PC_CODE_decode_hmsg_fields (unpack 32 283 CODE_decode_hmsg_fields) := sg 1537
theorem sign_CODE_build_dp0_only_at : CodeAt Sign.image Sign.PC_CODE_build_dp0_only (unpack 32 47 CODE_build_dp0_only) := sg 1820
theorem sign_CODE_unrank_wots_at : CodeAt Sign.image Sign.PC_CODE_unrank_wots (unpack 32 53 CODE_unrank_wots) := sg 1867
theorem sign_CODE_unrank_half_at : CodeAt Sign.image Sign.PC_CODE_unrank_half (unpack 32 15 CODE_unrank_half) := sg 1920
theorem sign_CODE_store_le_bytes_at : CodeAt Sign.image Sign.PC_CODE_store_le_bytes (unpack 32 6 CODE_store_le_bytes) := sg 1935
theorem sign_CODE_muladd_limbs32_at : CodeAt Sign.image Sign.PC_CODE_muladd_limbs32 (unpack 32 15 CODE_muladd_limbs32) := sg 1941
theorem sign_CODE_bgs_sign_at : CodeAt Sign.image Sign.PC_CODE_bgs_sign (unpack 32 270 CODE_bgs_sign) := sg 1956
theorem sign_CODE_sg_pad_at : CodeAt Sign.image Sign.PC_CODE_sg_pad (unpack 32 60 CODE_sg_pad) := sg 2226
theorem sign_CODE_restore_at : CodeAt Sign.image Sign.PC_CODE_restore (unpack 32 15 CODE_restore) := sg 2286
theorem sign_CODE_ht_open3_at : CodeAt Sign.image Sign.PC_CODE_ht_open3 (unpack 32 9 CODE_ht_open3) := sg 2301
theorem sign_CODE_open_pad_at : CodeAt Sign.image Sign.PC_CODE_open_pad (unpack 32 36 CODE_open_pad) := sg 2310
theorem sign_CODE_ht_sign_at : CodeAt Sign.image Sign.PC_CODE_ht_sign (unpack 32 245 CODE_ht_sign) := sg 2346
theorem sign_CODE_hs_path_at : CodeAt Sign.image Sign.PC_CODE_hs_path (unpack 32 23 CODE_hs_path) := sg 2591
theorem sign_CODE_hs_pad_at : CodeAt Sign.image Sign.PC_CODE_hs_pad (unpack 32 5 CODE_hs_pad) := sg 2614
theorem sign_CODE_pack_sig_at : CodeAt Sign.image Sign.PC_CODE_pack_sig (unpack 32 242 CODE_pack_sig) := sg 2619
theorem sign_CODE_fold_buf_at : CodeAt Sign.image Sign.PC_CODE_fold_buf (unpack 32 7 CODE_fold_buf) := sg 2861
theorem sign_CODE_run_fold_at : CodeAt Sign.image Sign.PC_CODE_run_fold (unpack 32 79 CODE_run_fold) := sg 2868
theorem sign_CODE_SG_fold_go_at : CodeAt Sign.image Sign.PC_CODE_SG_fold_go (unpack 32 1 CODE_SG_fold_go) := sg 2947
theorem sign_CODE_salt_tail_at : CodeAt Sign.image Sign.PC_CODE_salt_tail (unpack 32 13 CODE_salt_tail) := sg 2948
theorem sign_CODE_u1_offers_at : CodeAt Sign.image Sign.PC_CODE_u1_offers (unpack 32 43 CODE_u1_offers) := sg 2961
theorem sign_CODE_u_stop_at : CodeAt Sign.image Sign.PC_CODE_u_stop (unpack 32 18 CODE_u_stop) := sg 3004
theorem sign_CODE_u_offer_at : CodeAt Sign.image Sign.PC_CODE_u_offer (unpack 32 34 CODE_u_offer) := sg 3022
theorem sign_CODE_u_word_at : CodeAt Sign.image Sign.PC_CODE_u_word (unpack 32 27 CODE_u_word) := sg 3056
theorem sign_CODE_u_hit_at : CodeAt Sign.image Sign.PC_CODE_u_hit (unpack 32 24 CODE_u_hit) := sg 3083
theorem sign_CODE_u2_root_at : CodeAt Sign.image Sign.PC_CODE_u2_root (unpack 32 67 CODE_u2_root) := sg 3107
theorem sign_CODE_hs_again_at : CodeAt Sign.image Sign.PC_CODE_hs_again (unpack 32 23 CODE_hs_again) := sg 3174
theorem sign_CODE_hs_pre0_at : CodeAt Sign.image Sign.PC_CODE_hs_pre0 (unpack 32 55 CODE_hs_pre0) := sg 3197
theorem sign_CODE_fold_ok_at : CodeAt Sign.image Sign.PC_CODE_fold_ok (unpack 32 27 CODE_fold_ok) := sg 3252
theorem sign_CODE_SG_dbl_at : CodeAt Sign.image Sign.PC_CODE_SG_dbl (unpack 32 43 CODE_SG_dbl) := sg 3279
theorem verifyCode : Verify.image.code = unpack 32 1843 packedVerify := by
  simp only [Verify.image,Verify.code,packedVerify]
private theorem vf (o : Nat) {pc : Word} {n data : Nat} (hp : pc.toNat = 4096 + 4 * o := by rfl) (hn : o + n ≤ 1843 := by decide) (hl : 4096 + 4 * 1843 < 2^64 := by decide) (hs : slice packedVerify o n = data := by decide +kernel) : CodeAt Verify.image pc (unpack 32 n data) := sectionAt Verify.image pc packedVerify 1843 o n data verifyCode hp hn hl hs
theorem verify_CODE_vf_start_at : CodeAt Verify.image Verify.PC_CODE_vf_start (unpack 32 100 CODE_vf_start) := vf 0
theorem verify_CODE_hout_node_c1_at : CodeAt Verify.image Verify.PC_CODE_hout_node_c1 (unpack 32 12 CODE_hout_node_c1) := vf 100
theorem verify_CODE_hout_nodem_at : CodeAt Verify.image Verify.PC_CODE_hout_nodem (unpack 32 13 CODE_hout_nodem) := vf 112
theorem verify_CODE_hash_merge_m_at : CodeAt Verify.image Verify.PC_CODE_hash_merge_m (unpack 32 20 CODE_hash_merge_m) := vf 125
theorem verify_CODE_run_chain_at : CodeAt Verify.image Verify.PC_CODE_run_chain (unpack 32 45 CODE_run_chain) := vf 145
theorem verify_CODE_leaf_pos_at : CodeAt Verify.image Verify.PC_CODE_leaf_pos (unpack 32 7 CODE_leaf_pos) := vf 190
theorem verify_CODE_divmod_144_nhtx_at : CodeAt Verify.image Verify.PC_CODE_divmod_144_nhtx (unpack 32 25 CODE_divmod_144_nhtx) := vf 197
theorem verify_CODE_divmod_128_64_at : CodeAt Verify.image Verify.PC_CODE_divmod_128_64 (unpack 32 18 CODE_divmod_128_64) := vf 222
theorem verify_CODE_check_hmsg_at : CodeAt Verify.image Verify.PC_CODE_check_hmsg (unpack 32 94 CODE_check_hmsg) := vf 240
theorem verify_CODE_decode_hmsg_fields_at : CodeAt Verify.image Verify.PC_CODE_decode_hmsg_fields (unpack 32 283 CODE_decode_hmsg_fields) := vf 334
theorem verify_CODE_build_dp0_only_at : CodeAt Verify.image Verify.PC_CODE_build_dp0_only (unpack 32 47 CODE_build_dp0_only) := vf 617
theorem verify_CODE_unrank_wots_at : CodeAt Verify.image Verify.PC_CODE_unrank_wots (unpack 32 53 CODE_unrank_wots) := vf 664
theorem verify_CODE_unrank_half_at : CodeAt Verify.image Verify.PC_CODE_unrank_half (unpack 32 15 CODE_unrank_half) := vf 717
theorem verify_CODE_load_le_bytes_at : CodeAt Verify.image Verify.PC_CODE_load_le_bytes (unpack 32 11 CODE_load_le_bytes) := vf 732
theorem verify_CODE_load_le_15_at : CodeAt Verify.image Verify.PC_CODE_load_le_15 (unpack 32 43 CODE_load_le_15) := vf 743
theorem verify_CODE_divmod_limbs32_at : CodeAt Verify.image Verify.PC_CODE_divmod_limbs32 (unpack 32 16 CODE_divmod_limbs32) := vf 786
theorem verify_CODE_unpack_sig_at : CodeAt Verify.image Verify.PC_CODE_unpack_sig (unpack 32 170 CODE_unpack_sig) := vf 802
theorem verify_CODE_bgs_verify_at : CodeAt Verify.image Verify.PC_CODE_bgs_verify (unpack 32 279 CODE_bgs_verify) := vf 972
theorem verify_CODE_ht_verify_at : CodeAt Verify.image Verify.PC_CODE_ht_verify (unpack 32 244 CODE_ht_verify) := vf 1251
theorem verify_CODE_path_slots_at : CodeAt Verify.image Verify.PC_CODE_path_slots (unpack 32 58 CODE_path_slots) := vf 1495
theorem verify_CODE_fold_buf_at : CodeAt Verify.image Verify.PC_CODE_fold_buf (unpack 32 7 CODE_fold_buf) := vf 1553
theorem verify_CODE_run_fold_at : CodeAt Verify.image Verify.PC_CODE_run_fold (unpack 32 79 CODE_run_fold) := vf 1560
theorem verify_CODE_fold_go_at : CodeAt Verify.image Verify.PC_CODE_fold_go (unpack 32 1 CODE_fold_go) := vf 1639
theorem verify_CODE_fold_ok_pad_at : CodeAt Verify.image Verify.PC_CODE_fold_ok_pad (unpack 32 8 CODE_fold_ok_pad) := vf 1640
theorem verify_CODE_spare_bit_at : CodeAt Verify.image Verify.PC_CODE_spare_bit (unpack 32 6 CODE_spare_bit) := vf 1648
theorem verify_CODE_fold_ok_at : CodeAt Verify.image Verify.PC_CODE_fold_ok (unpack 32 27 CODE_fold_ok) := vf 1654
theorem verify_CODE_dbl_stub_at : CodeAt Verify.image Verify.PC_CODE_dbl_stub (unpack 32 39 CODE_dbl_stub) := vf 1681
theorem verify_CODE_vf_root_at : CodeAt Verify.image Verify.PC_CODE_vf_root (unpack 32 3 CODE_vf_root) := vf 1720
theorem verify_CODE_vf_packed_at : CodeAt Verify.image Verify.PC_CODE_vf_packed (unpack 32 83 CODE_vf_packed) := vf 1723
theorem verify_CODE_vf_join_at : CodeAt Verify.image Verify.PC_CODE_vf_join (unpack 32 37 CODE_vf_join) := vf 1806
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
