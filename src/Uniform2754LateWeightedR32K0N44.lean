import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K0N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,44,32⟩
def factors := Factors.ofNum 4850 8091 5385

private def p32 : Recipe := ⟨0,65537,0xd13da35cf71a7e300cffc3894be90c9e00d33da35cf71a7e300d1fc3894be90c9e00d53da35cf71a7e300d3fc3894be90c9e00d73da35cf71a7e300d5fc3894be90c9e00d93da35cf71a7e300d7fc3894be90c9e00db3da35cf71a7e300d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨236,65538,0xd77fcdaeb01b16200d780ed6ce65342b00d781aa68222d0bc00d7b869602f44ebe00d7c16513440fce000d7c68369a54ea0c00d72befe5a15f78700d774671f5b65cec00d79bbbd231fa18d00d9ef449e6ba335900d5de5706f8dffc300db40250f52331cd00d73442c25e083a600db95d3bf29ee08400d7822b2894dad8200dbf0abdf316ee7e00d7c9c2e7e3cb91100dd1619398ec8bb500d7b3cdf2cadc58b00dbac47b992a09df00d134cb1f441032300d77fb3741a256f100d780d332505d9ba00d781902d8c3764a00d7b8489edf6172e00d7c14451f42c55000d7c662a8556b27c00d72bc97817e3e9800d77440b1d1ea3fc00d79b9564a87e89d00d90b360c4ba65e200d5de3849743298d00d959afc09be8ac700d7342e789a3579500d9b687a2d5ca19700d78210edfee531000db0c74a630daa9400d7c9a22693e818100db2ae06148608b400d7b3a7854160c9a00d9ab42cc0344c2500d1338e99375b1a7⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨344,65538,0xd78ece59303854c00d79121d18026c490000000000000000000d73bdadfd390cb900d7462e1ae9fadde0000000000000000000d35cc0a4c3e6acc00d3fd3d3b3d4fc7200dbc4ed8d04f3d4800d79b19af5d78bf900dbd620620f4e51200d7a6ba2833fb47e00dbcfa70acd032f400d792b8b679f11c700dba0e6b8c93023600d74cd0798cbe05400db243ab5b11cb9e00d537e8846510ad700d56c82c5baf7f9500cd711bf55afc6ad0000000000000000000d78e42cf194a08400d790962097aa5780000000000000000000d73ad9f9d60058900d7452c8cdc20e120000000000000000000d354c98677d2d0100d3f53a46d04f63800d9ef3c4520d36fc00d79ad660cfd7c8700db018353d3c920e00d7a66048fcf75c900d9fcfba7b2cd3d200d7922ceb1f10e6000d9cb052641bfce800d74bce80d93889100d9417a55dd2f9c700d533e36af32e83100d37e91644e5b64500cd0b1476ee5baa3⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨228,71336,0xd5dd3a255ffb16c000000000000000000000000000000000000d52446485750fef000000000000000000000000000000000000d115a9e8535d0a100db97f281644cdc700d76169f1384d92700db6c2043e9bdb8e00d735e7bd54a6f8d00db2bbe7259aabbd00d5e0d4a907a37d900d9b078c8b8b01af00d53003e9e70021500d7c71b9a61f074600d1911266326759f00d1ae258c020ba2b00c9214cddd3547c9000000000000000000000000000000000000d5d925cb3b53ae0000000000000000000000000000000000000d51ed4d079fa6bb000000000000000000000000000000000000cff98b7dfe916b600d9c236b772e7d3700d760418c95a728400d99339766314aa800d73461f89676fcc00d94cf95ff6f2ab300d5dcbf2dc73a2f800d7e29a653af1bc700d52a8bacd722d1200d5fcbe2c47a341600d177675d44ef73e00cfca805c05057b700c7d03fd39aa0e51⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨343,78621,0xd907aa82105327d00d5882ea7925946700d7ab06d5020a53e00d533487f55c7e7000d738943337c12be00d39ab2808a77b8600d588fe777c9afe600d1ab112242ae6d700d3561fa28d0956800cd7bd5cdd6db04f00cba3802253a303400c3a46b1d88d3b06⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨401,84212,0xd1176832769f3e300d11eac6a6a44fab00d12372276e6a70500cda675666faf42e00cde2d938161778f00cf02a101aa3a0e156c5eaf0e636c014500c94b158a6933e7100c9c0aa3104149e600d7a10f909fe8b0f00d3536b1a2426ef300d736e0b976a3b1800d1eb120ee511db700d59a656409ff1a800d126b2842461ab200d3c26d39b0c225500cf0d8be0fe47f3f00d1410b2d974068000cb04500527b4d5900c922a08e011b1a100bfce6f5cf8e79fd00d1175b86d35036000d11e9fbec6f5f2900d123657bcb1b68300cda65a75e0053b100cde2be47866d71200cf02938962650a256c5ea19378249f4e00c94af297acb0f8b00c9c0873e4791aff00d5d19a7d57ac11500d3535e12843f19a00d55ce7dacefd76f00d1eafec586af75000d3cea2a42ae444b00d126a5d88112a3100d1ffe249edb9fdc00cf0d7e68b672f0000cf724add4bdcbb500cb043e8bc9735e500c74668fe978718300bfcdfa01b174bcf⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨489,88145,0xcd74d4b5cfe9da500cd7e10726ffdfee0000000000000000000cb18596c1522bd400cb3d6d0c20187a00000000000000000000c380a66b2408b6500c5a880255019ef600d5368f1f2992b9b00cff077ac779357f00d3ba0bc4b37631300cf56372e08c56f100d315a635cfca42300cd8479ffb42cb2600d1253b3f8fa8de700cb560f61ee908ff00cda5c45bca99de600c735c9c82d7eaa300c559b14af66afc100bd07b6a267b6e300000000000000000000cd747da5493029400cd7db916e6fddf40000000000000000000cb17c0b65ed003b00cb3cd341f67e5660000000000000000000c377b2d0542643500c5a575472583dee00d35bd1d950ddebe00cff0438085e275f00d1f1d41ada3b4b900cf5607a9034866800d139e80f1e2aaf100cd84227110caece00cf4db84af62d85800cb5574e8580bf4f00cbe4689753f7f8800c734410dd3146ac00c38dba59534c25500bbf276ae193b368⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨526,90339,0xc9e4dd7a0a5232e000000000000000000000000000000000000c776a990867a6a5000000000000000000000000000000000000c13bcb8294428e500d1a5b86c60e2da000cd4dc8e1015636d00d124eec6f912c3e00cbc0c6173eb152b00cf66619b09f239300c9ee682c88e0b0a00cd7002ab6bbb87900c79f8b35de867c400c9fa51571d310e500c333010c648a65300c18c64ae45a836800b90cbd46eaa8bd7000000000000000000000000000000000000c9e394d3254daaa000000000000000000000000000000000000c774a723a235728000000000000000000000000000000000000c131b3ed92eb6eb00cfd9222150d5ef100cd4d6321bc9bae100cf4a7d1e0a2da4000cbc009c8446283700cd95d66784793c900c9ed1e08b0d342e00cba36be61d690a200c79d803dac841f900c923206913d9ab300c32e58432009d4500bfcb637aa04277800b7e3f55539502a3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨563,91916,0xcd30ca00c214b9a00c9a954539bb76dd00cba1d774655e70800c91791283f66c7b00c9f337705fd1c6f00c7284e156b8459900c7ecdd9cecc3af100c3c7bfb70d7cc1100c535e2b71794c3000bddfd8f683f54e900bbda3f7e5b947fa00b38830edcbbfae7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨411,93854,0xc335dcbf575e89100c34058eca7045c700c3473bd0aa750ad00bf6c817c66e6f1e00bfacf3976ce300a00bfd1abfcaa4b01156b75ce241205c21e00b9b0055f2f3973000bb2247d4b433c8f00cb4a4c47b493f5100c70157832961eff00c9b67eb6c3fca8800c54862da950e90c00c7f4a9638adad5e00c34becdc57aa29900c5cb24b7b6cee5300bfe8f9240f0acec00c1f186f860e222400bb4fbc08a95134900b965cc5fc8d6d4600b10ceccf68069c200c33be5d077e98c700c34661fdc78f5fb00c34d44e1cb000e200bf76f2ef78afc8700bfb7650a7eabd7200bfdc1d6fbc13d7956b794c75c758afab00b9c2402bb53139900bb2b653af72fac400cd7e45185cf5dd200c7057305f7a1a3900cbfb7dd6f60341e00c54dbed288fe8ab00cb21b8555e460a900c351f5ed78352cd00c909b1cb5f8551900bff36a9720d3a5300c51fe7fe92f05b700bb58d96eec4d17e00bb9e18f03b28e2000b12393fd95abcaa⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨757,95451,0xbf5ba4340a41d2c00bf66ce90cf4fca50000000000000000000bbab5cd6f25ace300bbf3934d85728ad0000000000000000000b50e21f3a58c9c000b71af6cf152403000c77b326f2daa51c00c3255fce6b232bd00c5ef4bad1442b1100c170381ee0b4d3000c516d1660667a3600bf6e96e6d5ea6c600c30157db3493c2e00bd11e1640b6671300bf337696fa82c2b00b7977b31da52f3500b5bcf084e2291c500ad4415a4a7e4ad60000000000000000000bf6a5798e89473700bf75a5b071f0ef60000000000000000000bbc5a01e4726efe00bd075674e32a1af0000000000000000000b5560a2a9356a9b00b7394b830e437be00c9b6dcf6bc11c6300c32f50a36c466e700c91e9d66b40d67b00c17d60e8adc969400c742b088dc19a2200bf7d865e1a133de00c529d5f62a71a2e00bd1fb23318b515500c163d797ec1da5c00b7b787c3b4a392800b901799ea56f92200ad97189d0e02cb9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨853,95948,0xbb9094abe47a71d000000000000000000000000000000000000b90e37ed1e1859b000000000000000000000000000000000000b1b8d34c402157700c3a8f88342e4d9e00bf4811633b582ac00c3149a581ea3e7700bd9ae18805f9bcb00c137cc39df5945d00bb9a7e42a07373a00bf22f932043df0100b93302fbc02a90000bb65d8b1fdbefb400b39cbe576e5cc1900b3027097173f03800a949c50646b7b60000000000000000000000000000000000000bbacc6d26896eb3000000000000000000000000000000000000b928a76fcd73a78000000000000000000000000000000000000b31e77b2abbd4dc00c5ebd6ddaa436c400bf5a597a94e4c1900c54020414c3621b00bdb37f974f8b2e900c368dbd45a8609c00bbb6f9e5527d50500c150c1f7eaf8cf000b94e6a73809042500bd9e2732bf7430300b3df3b66aa27e1e00b52b1ade5d5f65b00a9c08671a355d68⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨995,96013,0xc312c3be67655a100bb8d0ca8e57d29700c16557b7d9fb6b200b9f439b88f6c35f00bf919525f5e4e3700b7f815bdb0c9a4d00bd71bc62b4ab26a00b574ab5eaccc06300b9b08367420f27300afcd2043117c95900b12f4964868e67500a5b073afe4b8ab7⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨567,109464,0xb598b4b70403b7700b5a7832b404e0ce00b5b13ca178e047400b1b09ec0d4c903c00b1fa814b2aef7eb00b3124d453521ede56a9b491b791c677100abee603d5b3e19a00ad4bb2e1eba913400bf7083e2d10a8b600b9d05a382ef004700bda436ecef3f44200b7fc5034672c50300bb9b939f58a7ce100b5b7dcaf34ff52000b949048af12b26700b31fa8b2965b71000b54a179272bad4500ad7f6b898d33f1000abe1a5836bb501b00a31ad6a6e620bcb⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨294,108192,0xb1c883b944675d000b1d79d4550b84a50000000000000000000af02ad171aeabcc00af2ca9454c629ec0000000000000000000a73b343023c076e00a93cc4f8c13975200bb887c97b59931100b5ea54fdc5d9a4800b9c52132baa486100b5102a9e8ca02ed00b7c4948ea18481b00b1e226527bf8ae900b578036affcccbf00af48a846af7d6c200b1a05508e28414900a9cab7d6e57e8c100a919ab8a3525d0d009f3ff3ac8d7448e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,107221,0xaf09fa61547107f000000000000000000000000000000000000ab49614180ee0be000000000000000000000000000000000000a3ebe43eb1f323f00b7afc33fac01f4a00b30cd421700c77900b5f7c7b10e6532500b12e29f812013e100b3ff1e0e82b3e7800af1092c7850800a00b1b0c76a293b6b500ab74aec81ac487900ade766cda5d6f1900a5c73d795d08d8400a53ff92d9c62205009b444d114037db3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨397,106884,0xb3e964ef110a89200af2eca861de8fd100b31e1c551f0102100ad54de72d42e09800b121d0009c84d8e00ab31ac7b1a69c5300ade2358f601a12700a78c1dfa43f02a900a9fd122acd968ac00a17c03cbcb3e27600a13c548921488a8009718ca2fdf77a75⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨318,107857,0xa7349f19951321800a73f7025916388a00a7468ac70a2b73300a33f13a31cc1c4200a37717129431bf400a397017cbc0a8da569b16f1b5ec9bf44009d54676c6e2d3bf009dca0a4fbf1414f00b1180a2bbc34b4300ab55f189182ad6100af43538c39e2bee00a97af7654415e5a00ad40297f846cae300a74b61cc671957900a9ff19c4fd7834000a3ab4223b0c876000a5ec4fdad702b64009f09046fd12bdd7009d4282964482376009369db799d629e4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,108865,0xa3583a575d8d41a00a3637dbc26a7a6500000000000000000009f777a7e2b6d009009fb66c971b925c4000000000000000000097af3cf246282070099b815d0fa9ed4000ad3903fccaed25d00a779d31440342a600ab6691bbaaa336000a59fd9091c007ca00a96231c6b1cf49500a36b588bc79363c00a7201944aa93ad2009fe06b89e1ddba500a33223c247f1631009b3e7d8773c265300998c5513734e7d2008fb0e41dcd095f4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨296,109051,0x9f8dc549693df1c0000000000000000000000000000000000009bdb40bf6e3b6b50000000000000000000000000000000000009557d7e3c71955d00a95e3edca49d4be00a3a3a24590cc5be00a7914ef2f5a7fa400a1cebc706b34dea00a58e98e22772c75009f97ab0d30d68b400a3488411afcb813009d0dc5f452b3be0009f657eaa3b03c9400973edfec45cb1430095cf62c7a4813e3008bc30f47de3c730⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨351,109176,0xa58ce8166df81f9009fd7f6f30e11b5b00a3c60cd22ebf95e009f03be4abbb6f7300a1c12987a3e9f02009bc64c50c31cef5009f6c2694763cc4600991e263519f46d1009b76aa405e8a5fe00930d5c6f635888a0091d84f08f3a4c0f00879623e57e856ad⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨274,110207,0x97ca43fb77af9750097da5764599656d0097e4e6467ead6a80093d12598bf68e180095110966042b6cc00952817966a0aaa0568b9f9bfa2529141008ded3c739b3ae62008f4a002db6e0b1c00a1c3f2fab744b5c009d096e593739c52009ffea70d18bcbf7009b1fcad0dbc6c46009dee8c2b1889a490097ec17bb51974cd009b822759afe475c009536b8e7b3bfb1800976d773e1c69568008f7d08144eb0ff8008deeb5c3a50474b008510d7a1a5364fd⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨237,111072,0x950094fe1342773009508f2720f2b6030000000000000000000911470ca9caa0f000914214029f341370000000000000000000894831b146cb1cf008b44f8572b80ac3009df73a0b480d58b009924a498e146afa009d1a974a46f7ca600973bcd06c40933c009b11cad75adbb9500950ec7dd433808c0097b588c110eded50091608563d26ccf60093cb0c95cfd695b008bd189d9347fdf5008b36c81ac21175500814eb0d2e5d2b2b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨255,111045,0x912a81e35b01fde0000000000000000000000000000000000008d619974bad19a40000000000000000000000000000000000008708c2e6b4e6e19009b19543d66cce0b009545609518b990d00993cb711a13ff0a0093609fa4928dae40097356793003497f009131df6ca7be1020093f6c052949ed42008d906da5d1414bd00910f55daeff55170087dd345221f4698008770a77fcec6cd6007d61d6773a440b2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110961,0x973f842ad08074e00916f675a2b9bb2f009567dca0a94939e008f8e50975bfe41000935f08c82214299008d58037e4aa365a009119834d4fb71e60089aef94811ac1b8008d210a50fe97a6b0083a13b999db2fab008374c7540046f1900792eab457549051⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111544,0x89569af81802f470089624273b0f5f8800896a097a754868d00855a4d86cd526b60085951524edb3d200085b64fdf9ce431b007bb37d685bb08a3007f5d43e5a4e5b4b007fd5b4c8d4f8875009361f20011f012c008d9572e55ce693f00918a9c883ebdd2b008bb1d203f54fb86008f79b185f94dc9500896f2fff982d834008d23cd36e8be2ed0085cb31f070b68850089119c8fe2fdb7e0081110c33698f41f007db5f67de5b8206006fe3f52d74b3da1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112150,0x8567d117d226d18008573fdbece349f8000000000000000000081726af1ea51e0c0081b4e1fd6d6964000000000000000000007763943c7fb7321007b63d3c83a509bd008f7298b81d237550089a7030091bf889008d9b29a8e5189ba0087c2ba48cd9e181008b88e78ecd565c600857c5d452a0bc73008933df1860127020081e088b315a0afa008534278489c5e3d007d17868b6dad51f007579774c4522b9d0067d70edf63fed62⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112270,0x817f839426ac3cf0000000000000000000000000000000000007d9e8abad873a9900000000000000000000000000000000000073611f23d00d367008b812e258655b230085b76ec3440ce4b0089aaf54cae6bb5d0083d3ef68700c0e9008797b51f1e5c3a5008189bcbce5a954100853e43f6b2614f0007de0c5c1e0a6963008136c06d270eb0300779e9a51af81e7c006bdaf1eb7c46e5800000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112815,0x878d17c28a337750081c417732411d580085b4cb5d12132de007fdc8758e4e83e1008399a5b9165f253007d855c2d78a495f008130e9ceb90a2e20079a687b33c1d90a007bfeab372257f9b006f9a64418e707030000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114924,0x7936c8b3c8d2851007948c9491ede15c007952faae33124ed00739e051df4988c8007516fdaa00ca3cb00753a6dac73e60170065fb18d6b94494c006b360d3f1a17a16006ba873dbc1ec38500838b403e4bb3978007dbe70459855fd60081a7985b708faef007bc738bc094ba62007f78ce6b705b439007959ecab4f0e617007bf6d5aca3bcc60007550d0eea780cc5007724e2015c7be67006bec15ea64ba7730000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117984,0x75080c5cbed69e7007516fe283dbc90b00000000000000000006f3abb96a9f343e006fbe079767013a40000000000000000000617df78bef8da3800673fb7364a48004007f6d83d6df118bd0079982be8aea8a51007d7c3ffe91f1db10077923e90fc46858007b44d6ea432946c007520e3df823c7560077a111beccccb870071076c435e1104400730496ba44e3fae0067fb6c5dbf0904e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120554,0x6fbd80b2fd1f29f0000000000000000000000000000000000006b1ce652ac684580000000000000000000000000000000000005d89df56a1ecb9d007b3d9ba862e7ee300755f5434e29de78007942e92f2eae3cd0073518772bc91eb200770c21f6b43764e006fd2c54fa469dd100735008389fe0dcf006b8ca23e86860e7006dbdc4807b16b2600637e367688ed4220000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122601,0x77077453c7052af00712140c3f43294d007506e2bb476b80c006f0fffc851d1c180071a90569cb0e844006b6983f5f81d0ca006dff59044eb66f3006705c4c14a2a169006948722c4e02fc70059d6dd8cdc414e70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10529908860004764333521667365667765141382987201613672077020635

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K0N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
