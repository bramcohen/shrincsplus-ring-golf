import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,36,27⟩
def factors := Factors.ofNum 5217 9570 5878

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d52c8f91c6088d600d52c8f91c6088d600d52c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨474,65538,0xd5c25cacce050a300d5c31b10427123c0000000000000000000d722a0a921be89600d72534b526b54280000000000000000000d73eb10a60f5ed000d75280dfddbc30000d90676afc04a5c000d3fe3afc9666e9300d95e5189541d54900d554a473bd05b9500d9d2e5f74e3c14200d5c39cc61fa746f00db35f69ebe8171000d726d78cbc5316a00db9256f5c170cb200d75ea0e109d5c0300dba121a2868827d00d102d90eb240fab0000000000000000000d904c10dbddb8e200d9053042c5745280000000000000000000d950591cbd1a07b00d9535c3007a68150000000000000000000d96ff3f8f38271500d98718f44995ce000d74e841cb59390700d72797b869c3fe400d7be737ba934ee300d78a96fa724ed7c00d9296117954938800d9057c0687d259b00d98a4c943208b0900d955457c00df31f00d9fc47ff97f7abc00d9954317a82a6af00d9ea9cb4745819e00d1fd670dd427667⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨609,65538,0xd719892278385e6000000000000000000000000000000000000d5ec27baa9a8681000000000000000000000000000000000000d39fb1eedce47ae00db1bb997c46fd0900d704ab20aee295700db33377cabceff500d718452d1076eee00db3ea53fdcebaad00d71a75a413f23da00db2ff4d094c340f00d5f4792c49131ca00d9c70c829f4ce7000d3f21fe061d02a000d5181a9389af58400cbf55b795cba323000000000000000000000000000000000000d945fb04852fe70000000000000000000000000000000000000d91ca86edb4a842000000000000000000000000000000000000d5dcfe4df07883f00d96e0639b3dc94500d92e08070dfc24c00d98ce8dfe08372b00d944a9904370e3e00d99c6253a35693e00d9470f4eae2bba400d98a766103a961300d921844141704ff00d926f466fbc603100d71ea4eef2e80c200d357ea7d4c7eabb00cf18d9f9f58a2af⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨487,69640,0xd97079add141c9600d91ecfeddce84fb00d951f49f223c00e00d901c6b1a743e6e00d91e4dfeaf87e4800d79af61bd80e81e00d7a9412d0677bf200d709ee6b0e7a16500d5c76464904075000d35be8990e49ff200cf4f30f770817a400c96eee44c38d1df⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,77563,0xd55d38a2f8c2bb000d5647e0d245f95800d5694493461eccf00d33e0797f3638ec00d363a24e11e281900d3790f7949d2c6b46cb729dba07cb8c000cf1ecc9ac9aeff700cf8a7f2e7cb5bf500db91f2069cd354800d7518ac8ac7f90e00db470e98e0b657000d70c23d26dd578100d9e07de7fd8667a00d56c857900e184b00d92ccc1f80c94a600d386a82a4c61ca500d7039ab5b2c63ce00cfcc689aa91d7ba00cdcdb5f61c6c42900c55615efb67cb5d00d55df1025cc17b600d565366c885e55e00d569fcf2aa1d8d400d33eec0dd6cdbf400d36486c3f54cb2100d379f3ef2d3cf7346cb7c8ff41e497b300cf204a6372c156900cf8bfcf725c816700db07dd1c51b880800d75223120d0e83400d9af4e47e35c9eb00d70ca071afe8f6600d93e05c1233702300d56d3dd864e045100d790a7c0e0d9b6e00d3878ca02fcbfae00d55cacfdab2221c00cfcde663522fd2e00cd2886674982c3e00c55b4811a24b71f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨571,83164,0xd3091195159fec200d30e7e540ef0f0f0000000000000000000cfc2cfe14c2053700cff564bf4928f540000000000000000000c9187a9e5d06e3c00cb5eec0ff0871cf00d96ed5de5171dd400d52c0a19c29322400d915cb6b41a88df00d3ba2d7ff74f4e300d7787ccbb0d5b6d00d312400effdfe8500d5b2576dbc5de0000d10b6f383a2aae900d35a721df298d5400cd073fdf1bdea0300c9f3338c1d7b62600c17d6e818b6110d0000000000000000000d30a2d2a37fbeec00d30f9c0aef0cd620000000000000000000cfc5120eaf3c42300cff7b93d83bf1290000000000000000000c91d3af0dda3ba900cb616fa88dd75f900d7e3f8fbdc9e79e00d52d277d153894c00d77049c79d219ca00d3bbdfad4ded44e00d5f4e4c3905ff3800d3135f39af4cdeb00d52298d7b9d007500d10c9f4706ec8f500d1d2b856eedaf7800cd08a5a788d376800c9524d5b56130fe00c17cb698b9ff701⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨610,86769,0xcf71100aa857ecc000000000000000000000000000000000000cd30377526aeb7c000000000000000000000000000000000000c5c82f7b6158db300d71cdd57c2c97e400d1ca4f590db730d00d59cb0c2f833ef400d1422c0401321df00d509239cf76871400cf7764cc7713aa700d31e91ba9265eb000cd4dd75b96d86cf00cf9c2740b2df96700c7ec3cc862e42b600c718cc38ba355c200bd68ed8b785539a000000000000000000000000000000000000cf7357467809936000000000000000000000000000000000000cd32481b436dd64000000000000000000000000000000000000c5ce1e2038879d800d578f2c17b01cbe00d1ccf07863fa88c00d5127af03851c5400d1441016cf6bf0400d361fe3f197a4a300cf79b158d37fce200d18107a7cc3150800cd4ffd49d727f9d00cf17314fba4192600c7efcebaa23c0c500c5801549179a0ae00bd60fdb0f6d190e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨662,89629,0xd307a56eb31958e00cf3e217c9562f6d00d17276f9d8de85b00cdada1d6ee22a9e00cfc6a694376875d00cbd5d7602372d7800cdcb2d76c6466bd00c972bb1222f2a5d00cb208623a4f9c6800c3675026c3c61d100c177e7d3024ee5f00b906e1436eca38a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨543,92616,0xc7ec721ae0743fb00c7fd1251642244700c903fed6a35757c00c51c1000042cf0d00c5507c731e1564e00c56e5b3d20686ce46bbdb6dfdc8c108c00bf3b32e998cfbf600bfaa6d4206a2bc000cffe16f8e98649200cb8faa248b2f93400cf56e2f3b78c43d00cb0241a8ff0612d00cd8bfacee80ca8500c907b7116e2637000cb6c38dff29f2a300c5814f9def805dc00c77dc51597d51e600bfee7fcb56e958600bdd83af3475dbdb00b554e5c7b2e48cf00c7f0b24c9ede27d00c900a941914616400c9061eef828c4bb00c51fc240c8cd1ab00c5542eb3e2b58ed00c5720d7de50896c46bbffde06a9e08d800bf414219b18541700bfb07c721f583e100cfe428ee815342600cb9274b6df0868400cf47a01fdace6a800cb041ceb47caf8800cd7c80dbd5635c700c909d72a4d5b2ae00cb621a614e0d2e800c58501deb42087900c77e9d6d1de4fed00bff48efb6f9eda600bdd2d662b038f5400b55dd0337a1597f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨540,95083,0xc50eafecaa72b8800c5178d686ec1dd40000000000000000000c1410d7641a905c00c17acbe85d801210000000000000000000b96ea226f64d3d900bb90c548b3e9f7800cd28413d666eb4200c7cb35811b294d600cb83dd613e7347500c72093a92ae4b0500c9b3f16cf0fda9800c51dbb3b6456eb600c78dd5d1fb64def00c1a15c28786345c00c3caa10915c821e00bd24d79788a8e3000bb285ec6d23746500b197bf92ceb9dd30000000000000000000c5194f2edfa8e3200c522393faf745220000000000000000000c15329e38f6695c00c18d34323a3865a0000000000000000046b9d0d34718753f500bbb4ba26acb17c300cfee37557db10d700c7d9fd55cdafe3a00cf43853f849f17700c72a353ba36a45c00cd6b9f77e66314d00c5286fa51ef7c5a00cb4bd6414db87b200c1b3f495ec28a5c00c77e8ba21bf316900bd37643b5c61f7c00bdee689b8d0f55900b1d75a22dc0b3ed⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1205,96203,0xc12f635b0cb88f9000000000000000000000000000000000000bd8a65b6182de48000000000000000000000000000000000000b7236160a7b2a2200c948db8f56ca06a00c3fb3d949289f3200c7aa387632b2f5400c33bce8f449f8d200c5dc0414b62370500c1372ca416d049b00c3b47e787fbbec000bdc42ffee02807700c1033e8d4a1307500b91da488d4fb60300b744c3c39ad7d7000ad9015f7bc9aeff000000000000000000000000000000000000c1465e925bd07be000000000000000000000000000000000000bdb42e5c1108cc4000000000000000000000000000000000000b78c0a8b517196800cd124d62e75c32c00c50d1d4a2d2383800cb63836856f9d5000c3504da186ccd1500c98d0c47668c3f300c14e57b25ea96b500c76c151d724b37400bdef1afaa0e5acc00c3b0798993625e500b94f302be9b068700bb0ee369bfbfd8b00af1b0b7002bb5d6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1350,96625,0xc92bc6b93b212e200c12f8c473b5900d00c782c2dec4070e200bf7af6afabe262200c5ad0120b7c84d400bd77d265ac5c4bc00c382deae2d2562300bb0e16d765465c600bfb3d49bae3eca400b53fe7a23b98f3f00b7087eb0e31051400ab0ea67f46d0b85⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨782,115641,0xbb622eaf36657c900bb6febf6b99bd0800bb78f2032241cc300b75943525d3962200b79738932ac456400b7ba8619bb7a82b46af2c23e21a2e1c800b16626fc49db74200b1e4489074af10700c580ce0e6c0b9be00bfcbb699588b09b00c39eed69f42fb6300bddabf97571c52700c17d9186eb4c9d500bb7f17d531fa6b400bf1cdb6d13185c100b7d0ecfd7f1755200bb073f3485f12ab00b318bd0711a656800b1407d12e21a7e400a749af5e10b6ae8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,113103,0xb778ef514992d2800b7865ddf8236ac90000000000000000000b38b5d92112ed6a00b3d06045badfa590000000000000000000ab95f330c12d19100adb8d177e10432b00c17de74df539df600bbc42bcc5dc741f00bfa5172a069c58100b9de6404572fcef00bd8f2420a68935e00b78fbf716f92e0b00bb390a5b3dc2c4700b3fe7038628a60e00b74267a505911eb00af45526ec04227000ad5953ebe9fddfd00a369ca87e4896ee⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,111473,0xb3a52d0df8f8798000000000000000000000000000000000000afe5e21477b0ec5000000000000000000000000000000000000a9336188e3bc13900bd8c1cf2fce74bd00b7d4a9412669ba800bbbbd560fea7b9300b5f8ed79cd8ec6000b9adf44c041d15d00b3b07344d7c433100b7599ad5d7d159c00b115c57726c9d3a00b36c09ae0517bea00ab32ff9052beebb00a97afa18e62cd70009f54031e8a377b5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨346,110791,0xb9ab5e61a779f2a00b3f722e04e85a2000b7e1447bd87f39000b3104645c7698a700b5d2d5ab8fd74f300afd0dfbec5a1c9200b3712d25e3e699a00ad19e572f18180700af6aef3a13da50000a5cf19a8ac291ec00a56c35189cd0334009b0eaf75663a8b8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,111637,0xabbefdf4b59a2a900abcf712bbd5a5a700abda3ef9f4fa4d800a7aa3c692bd93dc00a7f9f5b25d9c2b100a913b15090b6cc8469f2ba1e2add84af00a18fc136d0608ff00a30f8e2b5b13f1600b5d2875c079b90700b10f7cf40f33ea400b503ab2678536aa00af217ce083899eb00b1ec5fa630377c200abe19b4d1a4888100af741ac705cf58900a9221af76fbb9c500ab470d5770320f400a33b6c411363df000a14fafe3ab10f3000975daf1ad6600ba⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,112694,0xa7db1568f0d3e9c00a7ebb22023491230000000000000000000a3dae78b55dfce000a51920fe4e031ce00000000000000000009bc1f549e0d8491009df3231a3eccd9e00b1f22ac750cd2e000ad1e97df1208c8700b112fec94c28e7900ab2f4c35de8670500af03cee941a758900a7f749ffbba17f700ab8fbe3d4d12e8600a5364e2e5d17e5700a7867f1c593f4d1009f701eace3fcaf8009d925c759fefd75009398f29e10e2ede⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨290,112951,0xa505a7abfda15de000000000000000000000000000000000000a12034f8fcf00a7000000000000000000000000000000000000995e224741a5e9c00af0991166796adf00a92f50860d4be7400ad251355c08385200a74162d2fe862fc00ab164323847a9d500a50cb26affe776300a7b22b24679636400a14ba4fd0d46b3c00a3b5edb86dfa0c7009b5eef6f8d42a7c0099c4d8d7e07253b008f872c9041a0f1e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113095,0xab1e3990d9f6ae800a544784e3ca578300a93b5b2b1a973cf00a3572ee6992aa8c00a72a4650d8e99ba00a11cdaab4a4c47e00a3c9f98a916c7ca009d4d53eefa6caef009fb434981d9c2c400970a96b2a6270940095a4175ff1bbf70008b271750cc64eb8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113874,0x9d123dea2caa50c009d1be4553501911009d2254f736e675f0099055f19a0bd6b1009932d55f8bf02ba00994c88bac275736008f83a003b5a6d5f0091f5020228565ed00934775830f674c500a7321060b598dfa00a159f8d2fd5e7e600a54dd493d385c8c009f692a79b8a13e000a335fd28e41de92009d2698bdf2b7aff009fca9e72444b4b000995caf88fb00d62009b8e202815bdff60093784477ebfc05b00917a3ae83f23df100879e879d1d32915⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114313,0x99236d56328c03a00992d4bf26c13b120000000000000000000952612d0ddfdac8009558fc731af81f000000000000000000008d1da9a1a0296b6008f413186c5cb55500a33e315a3006dca009d6717345483e8500a15a6b5863329e2009b76b988840728d009f4354c03b40a1b009934170acf8ef1d009bec6b20ac54b3000957a6fec80331a80097e0c781b018408008fc7fe6c8ad3022008ddbc8b43248ca20083f8dbd65ff7c0a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113805,0x953ab244363e205000000000000000000000000000000000000915a6738738d187000000000000000000000000000000000000896ee7f42d8ca9a009f4736d898c746900997165f3d47da0a009d660ffd05f22510097842710a57833a009b51b118a7b292f009542faecf8da1700099060bfa852769700918da1a3c61cd08009507abf1cc560b8008ba09babcba1a3100895cdcaab1981c9007b032d6c12fbfbe⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113454,0x9b4dcba2154d88e009578dce6bb11fbb00996ddeb3ddf2bb800938c7072acee0c6009758212338dadf5009146ea45b6af9ed009505d04a6aa65dd008d773cf4c48d887008fe2ee2611edbc50085b94c2de568a47007f9d83fe6ac73340071c7a9389635528⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114427,0x8d171b5393279df008d2638cae8a2ca9008d2ec7b267e2e5d0087bb90cc794144600891db509db6041a00893d2da83cfce64007d14cc6cb67d9b200814e70af4c2ef020081c974d355eca8c009750f1734e310cb00917b04301dccdd400956c2d57beb0439008f8745245791b3800934b740ed24a2c4008d349c88dda5bd3008fd610e1a8f9dac0089510f70d3c9877008b61dd8420dd18c00830917637b863a20075d05220730048300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116092,0x890698ddd6c9f230089139e7711177ac0000000000000000000839f0d452fcfc0900850cffd4466f6d1000000000000000000077a0fe26ecdf277007d58dd40247faf5009345cecf818e9cc008d6c380a37853a500915aafca7b397a7008b718d62c82b91f008f35df2225a701800891c408854d9715008bb5734389acc3d008532e39a9858ecf0087698e3e5e9a166007f117074c9856ab0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117152,0x83f5f4572c8addf0000000000000000000000000000000000007fb5da1ed5bba7400000000000000000000000000000000000073adfd6bfafab89008f31ceb31fead05008954845b66f9a0c008d4298445210d5a0087567d51a770b39008b1e1da6eaa4c00008504d24c79f479600879406242c45c040081126b24708dad100835ad7312b1a92900799c46fd80186c80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117902,0x8b1a0c52a4e512400853930b1281594b00892745f5e5187040083382ef773357ce0087026b2127076ae007fd12b73ed8c86500836197434c9baf2007bb520e9bd1e6ba007f141d83be17faf0071010583ecbca0c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 273882050353158328872456646284417869893527594784810842117230284

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
