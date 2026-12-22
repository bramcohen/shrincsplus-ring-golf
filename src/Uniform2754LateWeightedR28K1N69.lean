import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,69,28⟩
def factors := Factors.ofNum 4259 5102 4413

private def p28 : Recipe := ⟨0,65537,0xcf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨35,65538,0xd7138a2dcdfbf7800d7143f9f83c65a900d714b6ca5b145bf00d753181f6389c9500d758c242bb5a0de00d75bfc8790cc4ee00d730c32a3f2dfd900d75e752502719d500d777423c75fa3f600d94e0fe471caccc00d543d7f01c21f5c00d9b87594806a7eb00d5aa9f9f0949e7c00db201f5d7dbdf5e00d71507fa765682b00db73c1783073bc000d75e08d9a3e37ff00dbcc72939c2ced200d7866feede4ae6a00dbbd61ba35b96ee00d1c506831638efd00d71007ca187bee300d710bd3bce4651300d7113466a59452900d74e7dd88f0f40900d75427fbe6df85300d7576240bc51c6100d72ad541feefd7100d758873cc23376e00d771545435bc19000d5c6389c1cd623400d53fe217c5ab48000d72b802f5c8906a00d5a555016f0f46800d787d2f4acb390600d7118596c0d679500d7f92ae053dc27600d7596e92cf68f7300d936d5347704e0400d78082069e0cc0300d918cc32b882a5200d189b4a487a06e7⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨56,65538,0xd754cfdd85739d500d75678f7b4122120000000000000000000d723467d279691f00d72b043058bb4400000000000000000000d3af02a85c1773c00d51be9a2896cd0200db62359409a534500d7442bb172b17e100db7b2c54554ef2a00d75882ad9974f9b00db853066fae216e00d7579b58badf6a300db7188e042238bd00d72ffafdb01dd2b00db1bd41430418d400d54aefa4d65d7f900d72ab0e8170b51900cf8efaf3870da070000000000000000000d74a26d0bac35a000d74bcab94ca94250000000000000000000d7173475b4fa7e800d71eda8b4439f740000000000000000000d378b9d452ce57b00d3ffb6e67bcf41b00d7e79744bec1b6c00d73bb7364b4446700d9055ea346bcc8700d74efcbb0c9cbf900d90cb982de7b2e600d74ce990785b81b00d7ff97bc0c3a17100d723c25c442d90100d78862c4b84fe4f00d52e5263bc1f5b500d38bf01b1032d6000cd9374253421177⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨44,69822,0xd5d635cd1501eb6000000000000000000000000000000000000d53b3dce30d9297000000000000000000000000000000000000d1aaa58a3dcdb6000db6edb02465e11200d74090aad83f5a400db514c879ab3bf600d7225024474138c00db2142306b23b1300d5d939864740a1600d9bc102b769ede700d5456de821a8f7a00d908a956cec728100d3103a16f5816e600d3d7555d64c6bb900cb95b3c10412991000000000000000000000000000000000000d5b383a0024b9b1000000000000000000000000000000000000d518748e5fb092f000000000000000000000000000000000000d13474b5407b6cc00d7fdb9448b926de00d7304417957517c00d7d60a5d1504ea600d7115a6c9de965b00d7942c6012f8bb300d5b670d1a75d4a900d7375846032784200d5224d947c92edc00d572f337169649400d1a41dc047938f400d13a217bb9abd1700c9b2fa5c839f8ce⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨169,77097,0xd7506d2ef456c1b00d5710eaad2afea300d719fd69087f47400d5287ff885f527f00d5b257590208b3c00d39c2e6e20728d500d527bf12de6853600d1ca968f56765fc00d32d7817835fc9200cdf67b94335e90200cd6852d572b743300c5de65ef85a8dff⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨392,82444,0xd1376cdf290f15600d13eb7cff6d50b600d14381f72fd1b4d00cf05af0d20b82bf00cf261b7e873992a00cf3894f931ae72800c79394b6327aa9200c9e8616a4da045e00cb41f6bc1b559f200d7a9683d190401900d35cfe704bec58e00d745287d582a95a00d303b44e91f30ef00d5bd671f099a7f000d146c555e64fba400d5030ed1de7454f00cf444e219cdf5f500d1a06de588cd6f800cb718fd64da861900cb2ec146dc32c2900c1e3bc79b06e07600d1351c8038c28e000d13c6771068883f00d14131983f852d600cf0313730a9bf5b00cf237fe4711d5c700cf35f95f1b923c400c783dd99d3f377500c9e085dc1e5cad000cb3e08f503b3d2c00d52b0650d202edd00d35aba958cf17fe00d3cb4fabff2d1ab00d301ff3cc7ff3b500d33bc87d63732c900d14474f6f60332d00d171c48193217ad00cf41b28786c329000cf2c078ca84b23e00cb6da20f360695200c79ade4764f444700c1d09415b270e0b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨449,86073,0xcdcca050677086900cdd69c29ac73e9b0000000000000000000cb8113aa7bfd46800cbabaf63d12ab600000000000000000000c55de9c1e1057cc00c754b2b363a011700d55b9252cadfe2800d1186e4dc254c8a00d3fcf635fb60bd700cf8f2f5d97d55de00d34d1895087600e00cddd88b6340a06300d1756e148a5053c00cbc7e93d669ad8b00cf28d8b46e1768800c7da7aecf332e0200c760de3ede02cd400bf311a813dface40000000000000000000cdc4d2d201611b000cdcec0f87362bb80000000000000000000cb77ea918a1be8c00cba250c53fd42960000000000000000000c53feb63e7c1e9400c7447db8773a20e00d1ea17d984c836600d1149158018db9f00d1689dbbeb04f8600cf8961f9dc38b9a00cfd9991bdb6b77e00cdd5a42fcdf2ea100cf0aeef6093bab900cbbe68a8464656400cbab021204e8d5100c7c98858e8c98a200c3e997d09d1eb8900bdfb10f0d9c0987⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨484,88169,0xcb4936fa22b6fee000000000000000000000000000000000000c91716d6cee99b1000000000000000000000000000000000000c33548f988ba9d400d303f05ab88308000cd9f9c30170771c00d173ce74b04e1bb00cd20ab59927265f00cfd9d2f69e805d300cb4ed38885ff29a00cf014db61fa182f00c9302df7cb676d100cb83913600df31c00c508a25438f5d8a00c3bbd26f12c36ef00bb4f99effeae27a000000000000000000000000000000000000cb3f3cbcd45d241000000000000000000000000000000000000c90b4103e21bf80000000000000000000000000000000000000c30fce218e0615700cf6f1fff1ef13cd00cd95e70c4478c4c00cf07e538055a67f00cd19520108e6df800cd516bc4903003600cb44c6d67f0921c00cb708707628c84600c9240947928280300c91764ec528bb5300c3e7988eb827c7f00c1355cf6c55e83b00bb0941078efb235⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨417,89862,0xcd040735f081f0a00cb193828bb0273a00cb6e906dcb07d6700c97c5cf95a4dfe600c9c7a6c9da617a200c7a56f8566b3d1300c7dbd647b5c8e0400c55c3fe41f93c7100c54a45425ae2cf300bfbc12d2824c2dc00bd74bec9821563d00b5db47c907b6e07⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,91882,0xc3e17b66a894a1300c3f0651d75bde6d00c3fa307b00de38f00c136bd7c60a8acc00c167fc1e064b37200c1840b3431cf1d088b97a02a0c413a7100bbaf22af066965700bd1c4d00cfb0fbe00cbd65310ae93b3000c7719aa2a0db0db00cb3ff0b82c0793f00c5e4e326678a6e000c97a6e9127e4a7d00c5006e5da99e7b400c76d9963f01e8ab00c195d95543f839b00c3b839ab0e7e50400bd465db1c04eec400bba381a5ba2c42700b3668436214421200c3ec001017c7ac700c3fae9c6e4f0f2400c5025a923808a2200c14051bf833c65500c171906128deefb00c18d9f775462d5888b9b3272cdc8b7cd00bbc27cad8ef3ac000bd25fa0013f61f300cde886378bd51a200c77870a04d6512d00cd4c5220cc7bbf200c5edf6db56d478a00cb89136875d7d8d00c505b0b2613800e00c97bbf1b762139400c19f6d98668bf2400c5c942a65505e3a00bd500ab104940f800bdb3bd620be889000b384690cbed9f6f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,93436,0xc126087fadee47a00c12e71e37afc1040000000000000000000bd907b1f424f15b00bdca3e368e1ea510000000000000000000b7483ac0487fb0500b932ff0c981f58600c924d37fe453eb600c3c915f6bd5534000c78833b35848b3600c3272ab3904d59900c5ca29cb3ebdcdd00c1344cf26eae5c900c3be4d7b97063b900bdf0b39601075ae00c1259da139f769800b9a92ec1430927700b92afd0639bfc9100afd71b2fdc1e2100000000000000000000c13418d487e03e400c13ca15a95da4180000000000000000000bdab8c8f85f633d00bde614402c74eaf0000000000000000000b78fc4456cbb59f00b956d5365eede9200cb30284f0f41ca900c3dae422bdbc08d00c99760f380eb43a00c3333b8ee3fd15600c7dbe479442356100c142919f9e21abb00c5cf92ab275651600bf06833069ba0c600c330fa42bf1da4600b9ced7dab27663d00bb368ee0bf6bdcd00b12b7b8a71a20de⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨705,93815,0xbd70c488c3c499d000000000000000000000000000000000000bb11cfb8bfdb351000000000000000000000000000000000000b51f1b29d634f3900c564c17c25f6c7d00c115f76a3ccd24a00c3dcd4246e3bb6700bf66bf4c334c50800c317481a0b5921f00bd78bddcb71d48e00c11335af75070a700bb30bbc06d8968100bd7278c4cd7d5fb00b5df40cc04e71c000b57b3fd38072d9d00ad0d62d3f3d7a79000000000000000000000000000000000000bd8e6c0632eaabf000000000000000000000000000000000000bb2fc32e14574c5000000000000000000000000000000000000b56d084c0c843a600c7728f98dbcedc600c127c7391c8265100c5ef47b9f71fb5b00bf7f6dc42fd9dde00c52216bc4d598cc00bd96aa714ba0eb600c31ddbfb472658300bb4fa60bb488d7a00bf80cec12b1101b00b719ffd9483557100b789ecc3c7a34ba00ad7336da2ebde5c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨782,93790,0xc3c366fa5e738f300bd734477b76dbf100c32dae795c9303900bbe2f439759397300c160c6b7df1effa00bb00ac442a65de300bf57e40793ce7f300b79f56716ca046500bbbc56bf868612000b339f110a4e18fa00b3bf89b79deaba900a99dc7423f89ad8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨479,98579,0xb7548fadda415d300b75ec59df58c03200b7657a606e8973600b3baa8c2f34b73300b3fa287143ff5ba00b50f2b5a9490d3c88ad4dce8ec9a7f6000af4b5e10b8d0fe300afb06aedce25f5600bfac6513f317d3000bb25c2ac070494600bf1070b75618b9000b968e8fcc6e500200bd2f9d96b797a2200b76a0bfe58e941f00bb1a62d11775b2200b51aa61ac1a38da00b75ee52541c804800afee42e38524a4900af8f8772e3459d500a73757523826388⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨326,99446,0xb3babf741607a1f00b3c684c1f459fbb0000000000000000000b13074d7c44174a00b157613690551360000000000000000000ab0d060767eac1400abdafd9881c245900bd16ba981d4149800b7787d964701e9000bb600ecb5b39ce900b5cc0f643afb37c00b988326c42dc99f00b3ceb57a689984200b7733c2f5ea787300b1713e1e793c89d00b3ecfcdf8c3d43100ad45bc0782b285400ad0f8c9a3d9b53f00a38c3aea1901d12⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨379,99579,0xb12754ee07e65ae000000000000000000000000000000000000adb1bd6db424e7f000000000000000000000000000000000000a7d26cc075f4d9c00b96ba137434f62700b3e70bdf9a52b9900b7cb58925c636d200b329faf89c4892a00b700bddec1a42f900b12d284af23887f00b3e88d188bf2ae900addd2c71101ae0200b14394dc06de23000a976c3538fde85e00a95c2c516428fdc009fcb2dd2530b3a1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨451,99935,0xb5e099dd7d9fe3600b13e778c360b47b00b52e1f41c589c8c00af838694be98fe400b34ebf04dd12a3400ad829f35d68554f00b13784d8a53825300ab244b4cc62f72300ad857f7afbf628800a5880cbf51b3fe700a59acffc8ed99bb009be4b28a3028f2e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨318,101178,0xa9c583898dad9a600a9d331e13d3792d00a9dc2e1e448f14f00a719b4df8b0cc8d00a74309eb1e67d1c00a75a96da8853baa889f88b8d71813b9c00a18eac849eb29a700a304049171b186300b33db5f741bfe5700ad9e6c2167b229600b18973fc1a90ed500abef8762773ea3c00afaa188735085a900a9e24d4157c00f000ad7ee9c2901a5dd00a7698899887eea800a9c3d81e78b1e7400a32927b1d1c3daf00a1f0ee16561ffea00997020d0967cb62⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨293,102151,0xa72325e2d1eba6300a72b0055b893cfc0000000000000000000a3806b9dc76c6d200a3b2939cebcb7cb00000000000000000009d4cf41f22a1714009f234e6e95c2d3300af9856dca4fa25300ab073e100d3cc3e00adf5c0e04bd3f7500a938acc561d315000ad0f2c0b4f4024600a730775e2002fb600a9f0144a330948a00a3d3eb31d83cc4500a73c575da54459d009f8d59177d2e30d009f5d40d7ed3f7240095eab3f48cae644⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨351,102286,0xa38150e021aee7f000000000000000000000000000000000000a1123ba169f308e0000000000000000000000000000000000009b25e93c2b2468200ad0722a7169177d00a750b00f757e4b300ab437a5cb45bbd900a590b08dcc2465a00a95f5db10bda08a00a38905c8c79db0800a74480a9b6e36ca00a12e041ef0b774e00a3a1c26d53a769b009bd222bfd90c2e0009bc802f9e460e350093230cd8d1526c7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102484,0xa958285b86c76ae00a3b44b7e108ac0900a7a5f9309374f6d00a302d4abae4e5ce00a5c7e3e2169fd69009ff78815632d30d00a39e33e815f38c9009d7442657223bd7009ffc8b94102fc0b0097f2e8693a19a5a009910f2a46481d41008f22528206c442f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103176,0x9d2afb2e233e0d1009d3382a30d6e65e009d3933c422b8fa9009975df633efcd5f0099a8a4f81ec82ff0099c558c549fdbb1009302052c603e7ed009510bc4455506f6009558be8b05d1dea00a5bd5d947e553f200a1198a2e0e2311900a50e8e1ef58ec43009f4a4ce9e173c8f00a3200a644469b0d009d3cf8b9076c128009ffe779d2d040cb0099d76281b1d2b40009d2c943435fdd9d0095866a65e15b03f009539675e1ddeea3008bb8c72e300c8f9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103428,0x997125c0967cf5a00997b22dc82bd637000000000000000000095e0a307878460e00970fdfafadd4bab00000000000000000008f4a575610581ac0091570377687332c00a30fa7631b59d6a009d568b85f70ba4d00a149305a9055517009b91489966f9c5b009f5f3898835968f009981fa7fe7ed6de009d3d1ffbd27a97f00972484690de1ae000998d625d488bfdd0091dc176bbe1ca1d009125287270ace2d0083e93f779a15f1f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103283,0x95bc302654aeff4000000000000000000000000000000000000932bbc966d6cc730000000000000000000000000000000000008b72fd4df26f1d6009f3f42d9d7259e80099925726c7c66c0009d837a11e1b08850097d8577dbf156ec009b9e041999269b40095c5abb69d2e67c009974e008d39f82d00934e451fbe407e40095c27d198f3d7ea008da61785d53f37800895d0bc302945ab007d6b1873f89d48a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103742,0x9b7496cd46476fd0095d4a47f6fd9a270099c0739f123eff30095100f5dc7440810097d5c0ba6b5c8360091fac085dda013d0095929d00e858f5c008f504c93dc039050091a4c31ce2671270087b578fc97523010081516e55e6c1ae400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105793,0x8dcf507e463b1a3008de6be903e68fe0008df402b0b46e77f00899426d371d6f02008b035ddeef12e44008b1f92716a3121f007f0e479ae61331100834a82f06e1f5500083c4761ebdf5e470097a1efac570b88f009304b2b4b9732f30095e9b59548f91ea009124c2a094a948b0093e76f44866739b008dfd0cbdfe3058e00917b557ec79a7f0008b31640d7cbcab6008d36fca155a6af200850647598dcc9950000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108551,0x89c130663db26da0089d62cbfe7399100000000000000000000857f96e44d752180085ee54c0b37f849000000000000000000079972c19c926bd9007f54d0283a4f2210093b21e21ee0907b008f0bdb607892bb70091ee797594b233c008d2374e62761cde008fdb2e8931727640089e41a376376c42008d68a54627e396b0087194c53081552800894071891906b8700810e741fec43b3c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110466,0x85b4c183a284a470000000000000000000000000000000000008198202966fddd000000000000000000000000000000000000075a3dd02b7814e8008faa1424a704be3008b04eef8356e765008ddce6d706b51e7008916c455731a56e008bc203bf0f9877a0085c5153cef84faf008952229160c16240081fc9b852a7bc210085354aebda616b2007b976f2b3ab5cfe0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111748,0x8b9418977aa84c40085ec7a68410db970089be7fbabd8de9c00850340970d2f1d400879d3ebf51d1b2a00819983e30645fa900852b23572bf7e8e007d9904d0881a8e1007fee195ba290e020071f5efdcd3a89280000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10192418200734024804460735430002420134109015523399036944217933932

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
