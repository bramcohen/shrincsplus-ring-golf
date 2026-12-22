import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,59,27⟩
def factors := Factors.ofNum 4282 5249 4457

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d349b4c39812b0e00d349b4c39812b0e00d349b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨57,65538,0xd5cf43b9f45b6d500d5d0021d68c786e0000000000000000000d72b9916b2293fc00d72e2d22b71ff8e0000000000000000000d74c374c887cde700d7600722054321800d90de126625cc0600d5064452e02b8e200d9683838c5ffd4200d55e331fd865e4a00d9e04141b93d7bf00d5d083d345fdaa100db3f3b056bf1a1a00d72fcffa4cbdcd000dba03d2608fe87900d76c2723315cb1a00dbba0cfe97bf9fc00d1c6d30f7edac350000000000000000000d7248b4d76a20a200d725054b2052ede0000000000000000000d77a1bf6f21179200d77d69cf992de5d0000000000000000000d7a1d4ddeb493a000d7bb3864707f0c500d57952b2c6f465b00d54b70303173bdc00d5f795cd8ac3ad700d5ba74f95229e6900d74f8d6160ca61900d7255867afb886200d7bd7d5b97de94f00d77f828dfe5977600d920800293cdd2700d7cac227f1128e900d91e830aa9f0fbc00d1f11edd6febf23⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨73,65538,0xd72f54eecd5ddb6000000000000000000000000000000000000d70ec343c86c5b0000000000000000000000000000000000000d504b7fe4d9b9c500db2dcb1f654053300d715659d13ac76800db47e50bc5599bf00d72b6ca7b2568f600db56582291ab78100d73047f1a96c32700db4b42f025e8c0b00d713093183ff6f700db0324f25b6e09200d52f354c682a4ea00d70bf7689de8f7b00cf3121589961562000000000000000000000000000000000000d77f0d49227ec0c000000000000000000000000000000000000d75580cc1d46ee2000000000000000000000000000000000000d5457d696b4bd8f00d7ab06d66a705c000d75e923708e8ad600d7d0972adfc9b3d00d77a528c7e09e5800d7e5d325bae555300d78044b3fc9ee1500d7d73ced11623bf00d75afaa9147719700d77004d7dff0f3a00d57bf09d523456400d369e34b8fa6ddb00cf7413d61c1e55b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨188,69044,0xd7c00bb7ceadbc600d75d21184a461dd00d79fc5a7544d27d00d73e24bbf8084c400d76747c48a10b4700d70434971b3338600d714de6f95f22b000d563c409ebbc7f000d5440a60474cb2600d317ad863dfc38900cfbedfcefe9783b00cb2910a394c8dad⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨334,76246,0xd3ea16c5293749f00d3f34bed58c4e9a00d3f9580a58c53c000d1eb3348cdb45f100d30ec10049f6bc500d31d160f5c1171300cb9393896524ee500cf0468659d7a95100cf5afbeae7c195900db056d87badda4e00d5b9b043b09e5e500d9b28df22cb2b3300d567731cbc34be200d949cde7fd5f43200d3fd76c276ec79700d7b3969739bf44500d3262e502d481a100d5a2233536c29de00cf8ff82d3c73ecc00cf4a43e0411b2a900c5bd49b53605ab000d3e727b7181938100d3f05cdf47a6d7b00d3f668fc47a72a200d1e7619c1d34f4400d30cd829f1b707000d31b2d3903d1bbc00cb8531f58e20c0d00cf00d000a7b989c00cf576385f2008a400d778124a9097cba00d5b758eef7d865900d739c8ba464733a00d5658357ff52d1a00d5ddc79884a238000d3fa87b465ce67800d53d0d427cbd23b00d3244579d50864b00d331b2310b93b8600cf8c5fc846b2e1700cbc401521d22b8300c5a79ccc13eb12f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨473,81367,0xd19a47c1545d6e700d1a1b4074093f250000000000000000000cf7d70294aad9f900cfa1e84ec3c503d0000000000000000000c9425d5c0797cc300cb562a4f972a09c00d90436ca6b286d000d3ad2075945960a00d79471a0f3bb91100d345836d547aba200d71c54e45121e1600d1a6d668e6e66e800d5599da015b438500cfb9f8af4ba628700d32bdf153583bca00cbe8efbb03be52a00cb3b655a39118ed00c3104c14fee3e6b0000000000000000000d194afd2a8f501c00d19c136977976dc0000000000000000000cf764decccfd90000cf9a9ee18d4ece50000000000000000000c928de4f4b0e30900cb484f49f640b1c00d5780271327967700d3a849d3b587c0500d5257d42ca3b01500d341a641be3585700d39deb861ced15400d1a12fe085eb4ce00d1f99a0b77666bf00cfb29663ad6266300cfb8b5fc88edf2200cbda6734b904cfb00c7c04e8ae79799b00c1c8b7081939bca⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨475,84935,0xcf365418d7e0a32000000000000000000000000000000000000cd13e98af24979b000000000000000000000000000000000000c713fc438b30cbc00d5b9a3be3190a4700d1664636c9fe75500d5481be851a715800d103026586d09e100d3b464739cf277800cf3b08e9b569f4200d1ee2f1a7b75cb300cd2ab4d246f9a4400cf7f5e28cae0b2a00c7fe918c0fbf66900c7805c0040fbe6300bf13ebf5e44b3c8000000000000000000000000000000000000cf2eac092216f3d000000000000000000000000000000000000cd0a6f4d5c199c2000000000000000000000000000000000000c5eac2977faf4e100d3400718b5d79d700d15f68eb829335d00d1ddd0b89fababf00cffb38563c7c5b800d13ed4e88f5c36000cf3353d8c60211e00cf6b1f2b4a7b83b00cd20fe0f255d80b00cd1b82e4ec2a67700c7dc4f8325ed9de00c512e35efcbe24100bdc08e52721acb7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨450,87982,0xcfe60b68ca8e83e00cf03b172ad0b7e800cf5d7ef4251b38700cd66c169a4f52aa00cdbb2cf7afe824500cb963812e0808ab00cbd518d43cfb6a000c95332174071ad900c941cdfa5e2bfd400c387e2fa60c02b700c134c1f75c3d4ea00b968bd31615d81e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨308,91080,0xc7c97877c490cd100c7d7d8565ee1ded00c7e1492ba27379500c51d8b08d73060200c54d81ea237831600c568d640c150c4b74bd30af07aed3b5d00bf6da881c29267900bfe6f831f3e38be00cfba57f0dd65edb00cb5cd9a1c384a7700cf2f1d017cb22ae00c9ccba74c8e7f6700cd67ee1bbf2474300c7e7b7be1cc0cc400cb594aef76d1dbe00c57a2de0ddf370300c78ced734dae81600c1189b447466e3f00bf44ce64309285f00b70541feddacb2700c7ca9949d3b3bf000c7d8f9286e04d0b00c7e269fdb1966b500c51e8fb6f497c5100c54e869840df96500c569daeedeb829a74bd36811e8eb0dd200bf6f902c60525a200bfe8dfdc91a37e600cf1ec1e4eb4f6b700cb5d9288427592e00cd8b795ad91de2b00c9cdb2686d25c0900cbd817b5f79372600c7e8d8902be3be000c9c9b95cba75bc500c57b328efb5ad5300c70dbcfc0805f6b00c1198f19c346dd400bdb453a6dc0880500b707e50e5c8f128⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨372,93482,0xc50df0fc87fab7a00c515f902711f1310000000000000000000c15eb14b1db20a800c195949d25bea810000000000000000000bb092444fb6034c00bbf3a35f703f52c00cd124c6ef71624f00c7ac0e4201fa1db00cb6e648e276fd7e00c7133fd19c20b2700c9a863a4f0248ca00c51b90940f3e4d800c79550f6ac3e20900c1ba2b14dae65d100c3fd3d68799cfae00bd60b86975457e400bbd173d529a06bc00b36699445e5b8520000000000000000000c51473f5304d97000c51c7f5201668420000000000000000000c16a08d4d989d3300c1a1010cfcb81ea0000000000000000000bb1a1605328152d00bd059bc1150016800cf38e7c0f54cfab00c7b5066970bb24400cda1f625496ccdd00c7191531179153500cbe41eeb3f1131b00c522192a109e79600c9ce5d03e42c3f200c1c5a4c7ae23ae900c72274fa8afd6d900bd6cb071cc0dc7100bf097b55611224000b364cbc175f3b7b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94438,0xc14539e4cd3a4b1000000000000000000000000000000000000bdcd40cfed7205b000000000000000000000000000000000000b7bb46237b1559200c9460f71a7ba79700c3faadae1376fc600c7afef48bb307fe00c34376bc221915b00c5f25bfda2c19ad00c14cab600594be000c3df2fa599e29bd00bf03401a27fd2ed00c134d92ff57e42100b97aea8ef69d71600b916090f1e9b23700af6e9d79b6c4c91000000000000000000000000000000000000c1557da2e99f6ad000000000000000000000000000000000000bdec546089db28e000000000000000000000000000000000000b7ffd3cbd70944500cb73f3ce1eddf0500c507e9be09f62a600c9ecba6e6fc92b300c35197aa75356b700c91c404016c8f5400c15d0ab50a36c4f00c71150a93059a4600bf131b3e3953c5c00c36051617d83af400b9a2885d1c0a5b600bb3d2b058761e9500afdcd650866ba69⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨913,94714,0xc7b51708985051800c13d668441aaf0300c720a572bac91b300bf95e3642c061fa00c54b78a8820e00e00bda2e9beb19a87d00c33a8697f0dd87500bb41eeefb198eb100bf842ac4c65819000b5b2ffefc8e7b6100b74cdb249e77ec000abefc9a4f7c4232⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨523,100252,0xbb09004e317830500bb117823edcc18600bb1707e98cfcb6700b74365fbc18c0e800b775266ae3bb1fe00b7917f76c48383e74afb5406440eef2b00b1bb59454ec988f00b3240f758964de400c364e2ca6ae28ec00bde5fbb88449e4500c1bd21eb8ef0fe200bd24018375390cf00bfe26fec52ee03a00bb1ad1eb29ec2c300bdaf5189f57d7bf00b7a37c867da40d800b9f4876f979182b00b34f2321156854200b1f60ab30eda49900a968bb7d98e49f1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨310,101145,0xb745e75f85adba800b74f432e0f225cc0000000000000000000b3a5e414e1c61c200b3e1018d8eaab770000000000000000000ad4e26ba82bb31e00af30b0508821a0900bfb6d71912b477b00bb25f46e2c7a7bb00bf0fcee20852fb800b95f7707473d51000bd26bd716ef93fa00b755c7bb88dce2800bb0d070957b73f000b5042bbde21a12f00b751a2b669a40a800afa9e428d23136800af426a5ec00c1b700a5b5d295e76e252⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨361,101201,0xb39d640d083e903000000000000000000000000000000000000b1203bb87511556000000000000000000000000000000000000ab15ab4734e527600bd0e5bf16e2952900b7676baf17d5b3300bb4f513d9353fe700b5aeec107dfc18e00b96d9ef22bcdc7300b3a63e382614b5200b750b7ea42358fb00b1402f826ad6e5d00b3a89f09357ea1800abd06e10f72239f00ab81f7a2ad8c16c00a1e1f7ef0a2fbd3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨433,101426,0xb9527884506c4c600b3bdae54ca546c400b7a27607399e55f00b30a25fd4034f1600b5c5208e96e37e200b101f6e2876eb0600b398c787586007100ad74b4c8b8a590a00afe5cbeb0c2829e00a7c4a11b9ba617600a7b1892fe9c18d2009ddbeef086fe0f8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,102591,0xad1f389339b206900ad28596e4fa792900ad2e583601298e200a95287b2941a23200a9873ba87e6694200a9a5433179c805674a1a5cc12f1ae49700a3b9f90dd05c03300a5230b328f9510100b5a94ddfd6cab9200b113d40aa4cef2d00b5032c8444865c900af43eead8bb722d00b31265e7195dd6b00ad326dd8a8cdc9b00afdd8a6c9b2341d00a9b8516d67f0b5500ad09ca3324b0b6400a54deb5d78f02fe00a5013df1bb0097e009b62c62ff82b7f6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,103515,0xa95f96236595c0800a969b5f727a96f90000000000000000000a5b896709080d4500a5f6e27628f7c6400000000000000000009f5e025be947af700a137615992c925400b303db7595f6fe900ad4d8215aa106fc00b13a70a08ddf96b00ab855480276339600af4c8943f15a86900a970c2e5686da5e00ad2714549704dec00a7102c7b977432600a9662276ab8e29c00a1b0150c7324ddf00a15d74b004204ac0097cc5c5c6c34abe⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨325,103583,0xa5bcd81c7041511000000000000000000000000000000000000a32e8fb7250b5350000000000000000000000000000000000009d288cf017f891a00af3e8c9b4c8ba8400a99621d8e4b018e00ad81f0790e389ba00a7db79c57a67d2200ab9ab347e9727b200a5c667bb5af7e0900a970eb4c537f21400a35021a7e8504ae00a5c6c0e906565c6009de368f2ef8f2e1009dad2e0749d625c009504d7d3737b661⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103684,0xab8cc9512b275e100a5f5bb8827af51c00a9dffdf2286269200a52529ddd07246d00a7fcbb71657844c00a3163a965dfd4ae00a5c209ed91b4266009f8b58cf2ccfc1700a3084bdb77dca2e0099e83dd232499220099ea0bd9656e31a008fec61449e886d7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104325,0x9f2d683c6040f35009f36d53204e8651009f3d1f7bb835dd9009b5dfc9936c5b71009b93e84a79cda74009bb263cdb28c36600932aa2547d6e9b10095ae9f44fd4fbb900971dc7cbe7c979200a7dc30aa62a08a400a32bd373f535fea00a71ce0ee01fba2c00a1599c6d16d654000a5283cd4653f738009f4149ddc98bc1a00a1fa90537266924009bc58bee87febeb009f14cfb27f5961c00974a79afaa233f700954ce4cd004932c00890ad3bfddc39dc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104946,0x9b526b324e024ea009b5ccf118092c050000000000000000000978fb19b8dc4d360097cf20ec280519b00000000000000000008f0297115d82fdc0091bfea0692888a300a50b50ddb9b19ce009f4f62601628d7500a33e19a2c92c711009d80ba949312fcd00a149d460f2b42a5009b63f0e18aebb07009f1cdf9022066a90097f8b85025a370e009b4577f4d4235fe009358d8c05473277008d75299f2776171008141e49a99d0997⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105188,0x977d6acce66610800000000000000000000000000000000000093d0393117532760000000000000000000000000000000000008b034a6cf4cb8fc00a1290e6bc6c279f009b744f68b8f2501009f60787334f1ce40099a9c17b54d309f009d6bb867226df030097869b2fb20714d009b362f424b36328009508d2d1a1deb57009751783d660701f008f05ad35fcd276100852a4dcd0693a8900000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106019,0x9d4501bf14f581a009795fee270c3889009b7d35d61acd0580095c97a2ad3bcd8200997ffc575246d25009394722dc1da2fa00973561a54796599008fe40696e893bfa00931c38152c7db3b00872d57d044a530d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108406,0x8f4fce87bc0b0e1008f6281ace1ccde8008f6d182c23080f30089e9ee42830a15d008b476c24e145a8d008b700481ec6b6d9007d745a1de90931b0081c754a13a37341008337aaef7272ac5009953873d68e6ff90093a4270e41d51bd00978260f51e205bd0091c7e551b40b0b500956f33c67f64642008f744f0cd5f3a09009307b42a1383870008b89a9e6ef41faf008d53ebaf302971000836954543c3efc10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111668,0x8b254152871e59f008b351e163341e300000000000000000000858474c86cffe0e00870e15e86e0dcd00000000000000000000791878a8de5b2d0007dd585cdfc4d37c009545f27ab1705dc008f8e3bfab7d9a91009366bfb53c03e0a008d9ffbd621590ff0091460683347c034008b3fa112d7974cd008dc0e5b0ccf4c8500873cc9c569e05cf0089379a8827f4eca007f7497731206dd90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114302,0x85fc4cbcff6bf80000000000000000000000000000000000000816c689bd5ec51200000000000000000000000000000000000075213698dacbf4a009123f2f42a2aa53008b6114edbd842ec008f398a71c5329c30089670972714e824008d14b6dbdeb5a92008709ab02d0e4f4a00897456b742222490081eed3d9c8cbb33008511e4c08da499a007b18a6dba5e61870000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116262,0x8bf23e91e36d18200872b08687b6bd45008b069cf597d6ed9008529bfddeb987b10087c3b12d23a3b5d0081a87dec0a639db008524506a5a803e4007d55f5caab2deb9007f9ba442e5cf898007159bf716dc7d4f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 52080411351442956206753717913678117529610316459060742114441566043

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
