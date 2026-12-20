import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,31,31⟩
def factors := Factors.ofNum 5390 10206 6088

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d540890f810477600d540890f810477600d540890f810477600d740890f810477600d740890f810477600d740890f810477600d940890f810477600d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨613,65538,0xd5bf5c0ef763e1200d5c01a726bcffac0000000000000000000d7209227479a1b500d72326334c90d470000000000000000000d73bb626977da2400d74f85fc1443e5500d904baa714b860b00d3fae1aaadec2c400d95c01724aa685200d552685d616fec000d9cfcb07a4209fe00d5c09c2849061de00db33d718fb1b31f00d724c90ae22ea8800db8f475e040c7ac00d75ba5fd405d75700db9c15e5a88f8c000cfb636802958c950000000000000000000d91495dfc3870d200d9150c78c774c3b0000000000000000000d964a2a7270cd1d00d967d8f8e07bf310000000000000000000d9855b18d47922e00d99e09d6dd9c64100d76263b3fbec33900d73991eb37a3f1f00d7d8fa4dfa1dd1800d7a2968046f73ce00d93b0840add0c5a00d9155d45891914f00d9a19e264237ae100d969e2c9567244900db0cf33df34c6d600d9ad24f6537d7d100db022dfab26cff200d1ca5c102be1605⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨771,65538,0xd714be88fb41a9f000000000000000000000000000000000000d5e19f1397764dd000000000000000000000000000000000000d38a65306497adc00db17a2d58529fa800d700e346428b26e00db2e94eee164da800d713fc7b327947400db396a6893d805800d715a987166a91100db2a16b7c0444d600d5e9e320b68aa5e00d9ba17020b12e3000d3dc435226c388100d3d06a0be71648600cb83dfe12229184000000000000000000000000000000000000d9562bf4e551d1f000000000000000000000000000000000000d9297cc4438d31e000000000000000000000000000000000000d5e3a288c1cee0700d980bc30ca7e6a300d93dd6934cc6fae00d9a0ec18a6ea89e00d955619b033b4f800d9b09b90589bd9100d95750b8d94817600d99c9ecc4fcfe6f00d92ea2e8500166200d931afca72f655600d724d09b7853b1600d32fcf7337a71c400cdd095e3e25bd34⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨528,69765,0xd97f67b63df112000d92a6dec9cfcd8900d95ec9e74432d9a00d90b70aacc4b3b900d927efed128b5db00d7a8077e69191f700d7b420746f4522a00d70f1d0c89d002b00d5ca0d444218dc800d353aa97fda5da800cf15dc210ab970300c925cf1bcaf1cf2⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨401,77844,0xd55fd979476e49600d5675a14167f42100d56c477a0a0d18400d3393ef547d442200d35f95436c1367a00d3756d5212d0e9b3ccb4331d78640bd400cf0f7bb5ca4cbf700cf78a11ece92ed100db9bcc5967d8b6e00d759601a0fe184e00db4d8ed5f81989100d710f124264062100d9e691b1dbc90df00d56fa2dbe07698600d92cfd945fae73500d38349d6efcf10300d5fab753ec0cc9a00cfb8facca6a774200cd7bfcda55fbc2700c51db2f608c9cab00d560c9337aa948c00d56849ce49ba41600d56d37343d4817900d33a6586fd9ec2100d360bbd521dde7900d37693e3c89b6993ccb4fb18d5e5ff7e00cf115b5f61c0c9900cf7a80c86606f7300db205eedd27d95d00d75a2664a160c4100d9d548c6306de5d00d711938c49dec6800d9579f5e672fd1600d570929613b197c00d7abe7f5c2be5d400d3847068a59990300d56b8cd4428123b00cfbada763e1b7e400cd04ee03feb20f300c520f5dcc7ad6bf⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨632,83570,0xd304c9448e3360800d30a491566e08f40000000000000000000cfb19a15b9f460000cfe449e95de916d0000000000000000000c7dfe098141f71300cb440bae0bef13500d9704b04999738600d52caebcb371f7900d915482a22dd7b600d3b83a1c18a294900d7749e847f5abdc00d30e184d36a363800d5a891440b0561700d102edcb0b579f400d34b8c15e7e335e00cbeddb48ba9827000c9a1c262c1ea45800c13bf3c910adc080000000000000000000d3063c77ae78f0c00d30bbf0e1e5c4bb0000000000000000000cfb4a331f462dfc00cfe76aa33a4a9740000000000000000000c7ef59b3fcba3b900cb47b6009fa191700d9032eecdc604c200d52e1f1db474db200d78838c764d93b900d3ba6d00d52596c00d7087fffa7a8fac00d30f90295e99c2900d52f2d36cb1b45100d10485a6254439800d1dcfb86df8a7f700cbf1e006ffab5e700c92cf56181e599400c13db1b2e23db7e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨673,87226,0xcf63506a737a384000000000000000000000000000000000000cd1edba8374cd77000000000000000000000000000000000000c581a73e268ed0b00d717e08d394999d00d1c15f49f60021400d593009979a341200d139be8dccb753e00d500b43c85ba30900cf699b79d914a4600d312218585d772d00cd3c152a95529cc00cf822cd68ea892100c7bdb24b41974e600c5cd9913b50309800bd1ae1b4ac50350000000000000000000000000000000000000cf665f7af8d856d000000000000000000000000000000000000cd21c99dd80ef4e000000000000000000000000000000000000c58cfc53a40256400d58b1c183e9b1fb00d1c4c80b040920100d51dfd2613ee4e700d13c3996cdc0b8800d36db7aee4412a300cf6cb17d635d05e00d1891681c6692b700cd3f1f5ecfc9e1a00cf17566a292c6c600c7c3dce48fe09a900c5506662786985600bd1e2e8865e50dc⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨737,90103,0xd30e858d1262b0200cf32364a1be7f7500d179d6ff9f1806a00cd9ad1a73d6d64000cfcba3683837e1300cbbc5f03ec66b1800cdca22be04c468a00c957ad3f6eba50600cb184346b0cad6e00c33121fa1a4341e00c13b4bf514a3c2d00b78995111808b53⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨618,93117,0xc7c5d82d43357a600c7d591a8efd3ba900c7dfe57b692150800c3fa11244cfa79900c52da1aa850afa400c549526eb1ec53f3cbb771c85dcf239d00bf05a93ac8de50400bf641df6de7896a00cfe1df2690240fc00cb78bb967a0fc8900cf41d50ea4b41cf00c9e34347670f63c00cd6ff82c32409b400c7e6eeb34dce30f00cb4cdd4fd8992a600c55ae4b5956502e00c74e5c884b3874b00bf9decc674af01c00bd67e8f6a9cc70700b3fa36b52aec70a00c7c9b688bfb3a3700c7d970046c51e3b00c7e3c3d6e59f79900c50058d89f2a2df00c530f1f0fdb7eb900c54ca2b52a994523cbb95d48969812c900bf0abbbb49b249200bf6930775f4c8f600cfded96d0463dd500cb7b4a56bd9659400cf41fdf2b4c267300c9e6a9106dc025d00cd724f5cb1426d000c7eacd0eca4c5a100cb531aee9555bdc00c55e34fc0e11f4100c760358484b447c00bfa2ff46f582fa800bd756292036c9f300b503bbe4b0ee5a9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨572,95691,0xc3e523de2f33ecf00c3f5a24b8d62dd70000000000000000000c1140ba7ea08b6000c148bff85a519740000000000000000000b91ba7558c2ba9900bb4527146c6997900cd1198c0d55271b00c7a6f9600113fc100cb637035b4aca4600c7076aa223e48d900c98aaa7f443dab800c50091361c7d48200c7612e85f8b982b00c16bf9a84a7cafa00c3873db4e19bb8200bbe10cf46bd5a7d00b9bc9e877f0a18900b128a5d35dfb18c0000000000000000000c3f75ce96c0d9ed00c503f91ed7eb28a0000000000000000000c123487d1dc540100c15840cf40f0506000000000000000003cb96e0562d8e348700bb61f117c721bfb00cfdda89f286d9f400c7b3ccebe6d1ce300cf36455b618f14000c70fc0123fc0f8500cd588384c819b5400c509c0fc5ad1aaa00cb344d1482762fc00c17ba5a6c32b15300c75586257d5066700bbfecbbf444181400bd841e82572d58200b15592a1908c2d5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1276,96938,0xc108128cf701711000000000000000000000000000000000000bd4a1e1f8f4ef2e000000000000000000000000000000000000b5ba6dcb5b61cd800c927f70eabc503800c3c70fbc67d6a4900c77c1cc311d370900c31857d7f1d4d4a00c5a2acb0c1872d100c10f2b8f9a177c800c3780c24b37a90200bd7e0001d88215c00bfaf11c164fc0e100b7c6cad5edc4c5700b5d91049a17d02300ad19faee27ce82e000000000000000000000000000000000000c11b1a4e474bded000000000000000000000000000000000000bd6bdb077cf02b3000000000000000000000000000000000000b72fbe4585bbd4c00cd025af1968122900c3e13fc4692a04400cb4bcf3b67f78a500c3298ce344d74af00c96d78aeeb6f77700c1225c9d0b32c9200c74842d9a98be4e00bda0b42fcd08d4000c3784a87c99ee6600b9098cd0759527200b99cf2efc62f97900ad8b73db76e455d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1459,97443,0xc9126dcfadb08b400c1073a30c57be1a00c75e90f7c231d1b00bf44d868ea5b2d000c57f31b15f9b23200bd3bcf22d7aacc800c35247b7265518d00b9b65f2bc0b9e6700bf6fa5497567bea00b3e0fe27dd8c68f00b585f87f7c1979a00a96722c721b2b0d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨856,119513,0xbb393c7f871d4cb00bb45f803efc212400bb4e54c5e72876f00b71dd38fd6c01df00b7537f4e8ad48c000b7721406a95d8213cada702d2ededcb000b10e54478d955f700b1704bbc226e26d00c580d3535a4b7a900bfbbc2874a4553400c390dd21ac80c5500bdb9c4cd45444ce00c161c4be153840c00bb540741c61a45500bdf6eaca6a25a5500b7857bd9bb15c5700b9b15227e20411200b1ac40920116e3c00afba2e9af58ca7d00a5aa2e177dfa546⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨285,116502,0xb7409a8d60564ae00b74cb45fe9855540000000000000000000b33af29cfa935db00b375aa413d04b1e0000000000000000000ab179c12360615300ad448825547a94b00c16cad2cfbb415600bba0b6ed0058cc400bf85ad335b2d5d000b9aa627d59946ce00bd63bb1dcd522f700b755297d17687a200bb0acfa8f72732600b39ce45676d9f4700b70248ac2ff3be600ade606565220c7400abceb99ebf1a72800a1ce1ca1a853077⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨315,114605,0xb359cb3e56b5946000000000000000000000000000000000000af77f8276588a90000000000000000000000000000000000000a7a058a775bcf4b00bd6a35cc910c6e800b79e04c30c2d23000bb8a19edc2cdc9800b5b05b474aed43e00b970aa6310b895000b363a6e81b667d000b71c699bb661ea300afb225d73950bce00b31ba5270bf615e00a9baf365bf47a3400a7f0db61bdfc88a009da3357315ca23f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨349,113736,0xb97790a0b52740b00b3ab74f3e926f5500b79b587557c1e8300b1c1397d560f02000b5821709988ff0800af711ff6861d67600b325946b5ea488800aba8a7cd4a9d75500af1146dbe5a466b00a534b4342178adb00a3cb36dd90784bd0099293d48a300822⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨312,114505,0xab5575385dc481d00ab62850f4eec3a900ab6b1932b13b2e700a7322059ce9834800a76e2ce00c2946e00a79063ee0ac2c983c9d69c108d57b25100a102ec453af937d00a1627c02ae8dc0b00b58b27be98eb52500afbcbf92ba83c7b00b3ac23d085dd85d00adccc0a7efa3f4c00b188d36c4616e9300ab70f1698af85c800af1cd2500c7321c00a7a61a1ca2ac56200a9d2cbe1ad512c400a19cf805e25e3eb009f87a7f096b171e009583369281b4d94⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨259,115573,0xa75ddf2c44eb53000a76ac03c0b1d4a30000000000000000000a346e4f4aac386400a3877e69bbfa74900000000000000000009b098011132682b009d3b0beab49185100b1972180897398500abc506bb72809c200afb57dcb47f418e00a9d1c4a72a3df4e00ad8fe4e9ee340e700a773be80447946600ab270c62894b79a00a3b2afdf217c9ef00a70e08494431b1f009dd7acf6899bf45009bcf041dd1d46bc0091bd8f769647aab⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨281,115866,0xa373d85e836eaf10000000000000000000000000000000000009f80727054b9a570000000000000000000000000000000000009796fdcf773420100ada28246bdef82700a7ce51aa0a91d6b00abc16925879dbbd00a5dbc0d803465c700a99cb56c57fe6e400a37e79395a3b69400a734f4e8c55e966009fbf74cfc95cee900a325e611d90453f0099b2337be894eba0097fe49f1a450073008d9e527ca99a0b8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨306,116018,0xa9b2b721c63fa3500a3dcc2901e19d0b00a7d2169ab73c1e300a1e9cdd7615d1e500a5aa8a1a4062acc009f8715b539d907300a33a70c51d5ba61009bb0b50bbeeea69009f1ad5cb9d3a6350095325f2dd6c338c0093dfef8bf4b49af00892c70a36e8e8d9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨254,117073,0x9b66296c0fae700009b7400317083da9009b7d16fbd9a91eb00973955325bb2a3500977685319c830de00979962535c9ba2b3c8d7a4dc6de85303009105ef674599546009164c6548c3ff7300a5c4c1d52d020b9009feb133b8eec8d200a3df7aab3d483d8009df0d3951a8b50100a1ad08213e49cdd009b834835efa1fe0009f2ee09f1d055440097af81e4ede4a1c0099e51f95d862fc400919ed13c4e19d65008fa4889196719cd00859a424824c45cf⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨204,118018,0x976e3744997293b00977bc71b45ef3b1000000000000000000093507e8151f442b0093926e4c802c9e5000000000000000003c8b1b44be0cf0edf008d43f81a40e746e00a1cd09095e88c06009bef51df19a00a0009fe523e0ac3a9560099f284ed859940c009db1fbb609458400097853fc76b2d992009b399c1bacafa8c0093be83ac8246a6d00971a492f724a980008de059fe6cc1bee008bfb9b2397bd7b00081df550da87b6e3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨230,118036,0x9385ee721176f1d0000000000000000000000000000000000008f8e78adfdd13a900000000000000000000000000000000000087b5ba3177c9233009dd60cc71459c380097f682b4bc0c0db009bef9da1bc8972e0095fbc06702175430099bf0a336ef9b0000939116a636dc46c00974943c2debec90008fceeddb2844d1e009335ca12632be6d0089c3498507a900a008919e11f0bf4490007dc47a17932d3e7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117910,0x99e638855bc7cef009502974fdfa043d009900960b7bfa6910093059513b4d4bd40095cec1386ea0a5f008f9c03f582ec52a0093510717646a09f008bc477f435d80d2008f2de6906c744cb00854a9d72935f1ed00850271d078b27d2007948c2e60f16a49⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118491,0x8b76e9c42fb62aa008b84defff0bc823008b8e2f989aa4f02008748600633da5a000878616244b661860087a8f924e359e24007d240983d7b121f0081077f11d4daa23008166ef07f64bc5c0095eedf87e89d0820091063970fef295a0095029b7199d92fe008f05d1e92f638c90091c980fe4a17773008b945ac0206304f008f3fc4ba0d065da0087bee5d846d747e0089fdb55a262c1340081a376e3eeb8b04007df210947a160b2006f69fffeec28f87⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119078,0x876e4c76df3e70f00877c1672c96ba9a00000000000000000008345b2273c727ad008388ca997b96f88000000000000000000077c3acf7cfcfdd3007d0830b1e27ed050091e09dc334e8f90008bfb9587ed2745b008ff4288f489deef0089f90fc8a6fd591008dba4fb22b14d77008785976cda2f65f008b3ac1b03f4c2110083b4eec2c855581008711516fbd389f1007da6d2bafec95a6007537cd785d56167006709e9f592d2495⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119085,0x836eb078a719d830000000000000000000000000000000000007f5ca6235c0c2d200000000000000000000000000000000000073bd9fade8da67e008dd076b3b4a77570087ea7e421e4876d008be3b24f79c80e90085e8c496aa5c2000089aceaee2448037008379a86315725be00873290cccfa080b007f9d322a001449600830ad57bbc4a612007933592ce3546f2006b1e740fd64302a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119349,0x89bfe4a8a3c7cbf0083d88ad372dfaa20087d07779324eb960081d40b3b1a741bf008596e43046b4e84007f61d32628cd66500831808a332d1fb8007b5a60e43d672a5007dab1afd743af20007102f2ad403b8970000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,121123,0x7b0d96b521df3c0007b1df2af4a9da2e007b2735ee55fda9e00754967d925c6d7d0075bf6be9810b69f0075f985e0acf148a00673ff787243e8fe006b87457e78e73d9006d0bd1f20c8c90d0085a56043cf18694007fb9bb1d91d11f40083ab9d678c2c5bb007da955599ef0e4500816572553e39214007b2d85a66d150a0007dbc846d0b73c0500770f1d4428c687f0077d733e4af3f457006d367ebaa9883a10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,123838,0x75bcb8a803363d50075d736726f23fef00000000000000000006fe05ce6af3b66c00715afaa6f95768d000000000000000000061e2067893cede30067937787358e0c4008174dc2048a7c92007b83181da623d67007f7102fbdee64a700796a1e76f9ad7e4007d2a128ed5ffcb40075e8be8f18273ce007967149e3a4832c00719cb3ae5e5211a007396a0c8891308b0069402c3b59ff37a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126186,0x716d0e2f2c3c1de0000000000000000000000000000000000006ba283ed491581e0000000000000000000000000000000000005df10ca5efd1dd7007d38ff39d87cbfc007742409e48414f9007b2f8dac5dfa640007526b14e55239290077ddcfec113562700717f7d99381b850007518f4b0b6380a7006d2b4e907a6d8e7006f51a28c9d3a23c0063e255de62f177c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,128221,0x77f7b3afc72bfde00730172f3e2968060075dfb5331c303a8006fccffb81a3808100736f670287d9002006d1faff936d42ef006f9dd51314bc9c70067776b50716d35e0069e67e1b87489a3005b291b07211de570000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6676984253363958529675547233091676660027195968789031198760215

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
