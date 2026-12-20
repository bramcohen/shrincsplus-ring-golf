import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,44,30⟩
def factors := Factors.ofNum 5022 8796 5623

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d514408c1531c0700d514408c1531c070000000000000000000d714408c1531c0700d714408c1531c070000000000000000000d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨337,65538,0xd5c7ea727c0726e000000000000000000000000000000000000d728858be171ca7000000000000000000000000000000000000d75762486c4b39b00d9093a939e9f86900d501c9a0a080e5d00d962029be7b7da400d55836a1b2b35e900d9d7de142efb84800d5c86c28593d4a000db3961edeb116f000d72a2863770f9e800db97591e9b7009300d76382499864c9d00dba9abfca62d3bc00d1461be7173ac45000000000000000000000000000000000000d7e4440c212ed9d000000000000000000000000000000000000d93ac9efce5b773000000000000000000000000000000000000d96bcb28a14436600d736b36027ac8cf00d711fa35262757d00d79eaadd2543c6e00d76dbd74e8e4a3f00d9143cfb96900b400d7e4cf5247145ae00d96e6a04fdf34f000d93c8ba909214e500d9d90a08cf5781e00d978d005e37e28f00d9ccefb18ebf85e00d32894e6a91f74c⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨539,65538,0xd953691d2b86da200d918730fe1c401600d970562d121cb1c00d92dcaff71de8d400d97f60550e93eef00d930bedd9ded75300d97043175e9de7600d90f62e094210eb00d91711c7879141f00d714f95a2c32be600d388d2fc64a5e2100cf5eee9c70b4cfe⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨448,69465,0xd77bea1412c0c1d00d7814e65cee5be900d784d8f3b04f86100d5b86feed62577000d5ded01cc2e3a3c00d5f4adcbb5805c700cf8b6580afd494a00d300d21bfea104800d3568f5cfc9a8ce00dd35d0253d49f0700d90e9cfbe6cd02a00dd1bf14f98544c000d7e7ebe9cdfc2e800dbe177b7e92291200d7874294cb5c77d00db667074c7233b600d70146f1442eb6c00d988c136c14267d00d38b087d41310f400d3618a27b7dc96c00c98a34b28e875e100d77c4f81b6eecbd00d781b3d37313c8900d7853e61547d90000d5b9065c61e2f2a00d5df668a4ea11f500d5f54439413dd8100cf8df7ee4a2352100d30176b76534b3f00d35733f8632e3c500db730e685a818bf00d90edd669e706a700db552901173f07d00d7e862d35017b5f00db2224494e7edab00d787a8026f8a81c00d9b1f559ab0b13a00d70192280a0d74a00d7dcee08075ee2100d38bad18a7c4bea00d18f00fd2bfb3a000c98ecd7f7378ad3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨608,77028,0xd5628d0c7250ab800d567f8e135dfe1d0000000000000000000d363c74e89f86b400d3823bba608803e0000000000000000000cd1fe3fbded9a8900cf42d95f79961ef00db82aae5a73208f00d745863cd74ad5900db3db55002867de00d7059d6eff218ac00d9db006e9e1b63c00d56bb5f5478f20e00d93359044419f0300d3964314189f58e00d71b494a614789000cfd3ffef5696da200cf0d4b18b29bb1c00c5cca0ac94bc42b0000000000000000000d5633ed6f648af100d568abd7f3e55dd0000000000000000000d3647440a7b153b00d382eeb428558b10000000000000000000cd1fe2ef639f24e00cf430b8ce2c978d00d9d262215903c3d00d746267844c4aac00d980c78403a8df300d7061efc81eb18800d9208fc0e7316ae00d56c69b89074fef00d7773f57605d2fa00d396f9e16e43c7200d55b43b3fc2b86100cfd45124676c3db00cd3f273f449458d00c59b182cc4b22aa⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨547,82348,0xd3178afd266f3f3000000000000000000000000000000000000d100a45251f0815000000000000000000000000000000000000c9da56ccd48405f00d96fb733f6fe38a00d52de42e88f4fde00d91985d4169151000d3c235ae95287ae00d7828ee8f0299c600d31b69a33a98f0a00d5c2c65831a7ff600d1149fc9f2bf3d600d3647247632217700cbd22853a3033a400cb3c71f510d9cf100c1b4c3e2e735933000000000000000000000000000000000000d3181f9ece10ef5000000000000000000000000000000000000d100cdaace5b7d3000000000000000000000000000000000000c9d1863c3096f8200d7bd95c5cbc0b5e00d52eb258d61a19d00d756c1c1a5d74ce00d3c35546a531a4e00d5d8529ad1c00a200d31bffe70d7a16800d51504c1f6c9a9f00d114cfb2c16346700d1b8e5bd72c05de00cbcdf926a6284a600c982a02dc60439100c189ec00a39d8a9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨574,86521,0xd564be185ba6f8c00d1d9d2b36b96ee300d50439dd4b871f200d14cf9c08490a1c00d34e8c20c4c395800cf805b9d6803bda00d165340013ae22e00cd462bde43776f500cde52c715c4722700c76ecc0a624452600c58e77f6b99b77f00bd46fdbdf1f9db6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨457,90324,0xcbb042084fcb1fb00cbbddbdd8a570ab00cbc6caa2381610100c90ba01288a0b5c00c939bf7900e6a4500c954072b1311c3b56c10c567f3ae517f00c34c808f69733ef00c3be0bfb90c346000d39a5fd13cbf91300cf44d5c31dd21bb00d31b7586bb21bc400cdb0787ab1c370a00d1530fab7da47d300cbcce097f4d05ed00cf465e98a8056b000c964b45298501cd00cb728a4f478927900c501c4be5ae449800c3199f80ca5245400b9af96f52a62d6600cbb4055109d42df00cbc19f26446018e00cbca8deaf21f1e600c90f0d42979b91d00c93d2ca90fe180800c957745b220c9fd56c11f2204400d63200c352d028c74389c00c3c45b94ee9390d00d36ecbeab99502300cf472cf93f748fe00d1fdeb69b58273700cdb3a83a0c7f29300d1329f352e068ea00cbd0a3e0aed96d100cf2a5e17c62e34c00c9682182a74af9000cb5bc9d5a70ab7a00c504ec8b09cc6ed00c30518629f707a000b9c0287f9c87891⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨521,93228,0xc7f6b6081fa4de000c902f2a2aa27f0a0000000000000000000c5406ecffa5785100c574a7e1a5e7be10000000000000000000bda479fef04e38800bfb5c74f4179ad800cffee561a2b5b1a00cb8f33758cd390900cf55dc7357f26ae00cb0110d7e67fb7a00cd8be0bd67e6cbb00c9083bf7558888b00cb782bb44c5296900c5977c23404752700c7d052c816f337700c13a48b245d79bb00bf65eef68264ea900b707d9d135dd0fd0000000000000000000c7ffb4716ffd92600c9077cfaa2259110000000000000000000c54824b84978daa00c57ca41d0b72e6f0000000000000000000bdc46a647b78c2100bfc5ea4c590540300cfc9ab049a3848900cb953b836e3300a00cf343923010311200cb0519e037863ad00cd669dcf59ba9fc00c90ccde5e1e865700cb57ab2ddba8ee300c59fa4fec2f467700c7ae84bba5b052000c142f277d8f9ad300bf4c8716eae569900b7102d406d062dc⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨599,94549,0xc52898f3201a1cd000000000000000000000000000000000000c19acb22bb2b2fe000000000000000000000000000000000000bb59fdc03e4209a00cd2ce6eed17a66e00c7d37d6c5a0d0ab00cb8dbb4d597e60400c7298ea592b3e7c00c9c8836b2eac27d00c52f92d17bb7b4200c7b25ce349c3af400c1d0969e0798c1600c5114a0faa24f9400bd412cfabc29ae600bb9f17683a2a76d00b313ba6b13e1e59000000000000000000000000000000000000c537bff2146aa11000000000000000000000000000000000000c1b5ffa42d820c6000000000000000000000000000000000000bb93a39ccfc25ac00cfd989ed15e980c00c7e7ea338ea9dfa00cf38f611ad1b60d00c7370566b10690500cd6736e8a68996800c53ed060322b11600cb55c8f7185aea700c1ec6208153499100c7ae156d66e2efd00bd5f996182ff33100bf469efb1344c9e00b3412e22552208d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1354,95089,0xcd115045b5d13e400c521c5d627aa04a00cb671bd2f942c3e00c370217eac6b2e200c998a089904485500c1770f1cae4408c00c77d9292b5d027a00bf1874a922f8dbc00c3c66fecbf07c3c00b95a45dfa21280700bb519cce7d1698a00af5e39d9f597fb7⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨761,110793,0xbf4bbbeb31ca40c00bf57f6fbcb9ae9f00bf5fff609e040f700bb5a271283342c700bb95c4e3d96832900bbb7bcdd955da3c56b3723881acd6fc600b58a95982770c9b00b707011f675923900c933a17e749726400c3832a72ba81cb100c75ac3b33dff54300c1a2cef2431e78600c54f6b342a9eddb00bf6578627f8c23900c308cd55f0b893300bbcd4b0511e662c00bf05bbf998ff73800b72f3886a00200d00b591521592b1b5300abde6236803ef95⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨286,108938,0xbb6f4c3793fb86d00bb7ba28ae8e02e00000000000000000000b79c448f479c11800b7dfc9a6e2baf620000000000000000000b1037ed49e8b90400b1fb3cfd839ddfd00c5425d2e7ffef0500bf914b96a4df13500c37195cf40061d300bdba3c712fb2e4900c16e373bf8c0ee400bb843eb9c8db18d00bf2dcff3ad84b5000b90668bcdea6b0900bb4b986bdb4ec0800b36cf3b76c3afe300b1ce71ac62d74d100a904b6db501551d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨316,107680,0xb7a9dbcff386770000000000000000000000000000000000000b5066d1cc267914000000000000000000000000000000000000ad908e8b8c6850e00c15dfcac03f4bbc00bbb2d8527bfbbdc00bf96984aec75a0400b9e68b38251d71a00bd9a85e4ff2239600b7b48bd69604c4c00bb5a0defe9e874000b529269d29f861a00b784b6858d22f4c00af6c7f8c29a8ede00af021ec1059f12300a506851c97d5225⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨394,107153,0xbd899663bd92cef00b7e655095e3dac000bbcb10764f5d5f800b7110dfbfeae89700b9cfd769907e47a00b3e871e0b18516800b7813d486491c6e00b13c2c69a862c1600b39753fda5ac88100ab3412e6601e31400a9fdb22efa216f6009fc7be2303bad02⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨318,107984,0xafed6cf024092f500affeb5ad5b47e8700b10507dc112179b00ad000abaf9be61700ad2cc0352e0c5d500ad4639af4105f7356a3c0f5c66da7a7800a7133c67e1d638700a7729a368f2e93900b9c0a0b4c9aa78700b511adc9574460700b902b835eafd17e00b32f05658f3cc5000b7000619de7d4cf00b108e5cb0b99dff00b399099543ec90500ad5663faddc6d9b00af8c5814f21670e00a7acf7aa98f00d500a7041ab6ce01873009d2446723d4a375⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,108880,0xad13d06c040910e00ad1cd0f3798bd050000000000000000000a92e2c84c9a46f300a960866cd03ddfe0000000000000000000a15a8ea4f3dd92f00a3630eecad526b400b5f5003b1d8f26a00b12e405006751f100b51ef96644d564b00af4cbfd374c1a4d00b31baa80e5669b000ad2318100d1a09d00afce5a3e4d28bd300a9821d5b9f882a600abed7ba259c484100a501456f967bc2500a33eef9d2098f1b00995bee2662de853⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨302,109003,0xa93f514c2d6b507000000000000000000000000000000000000a57e97269f32d7d0000000000000000000000000000000000009f13791a0927d9100b31892c6b715b4e00ad501768335c10700b141aab39e51b7b00ab72e464137084500af3fd669f674d7300a9473d2ec9556d800ad080dbfb77fd6600a5b21cd2542741f00a91ffbf12856ee200a1009e2204c0493009f72a7326bf24d90095673953d4bffad⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨365,109125,0xaf3e5fc52e2341c00a97a717b05c5cc600ad6c63278ede54000a7a0c971ab7805e00ab68b43791c6b5900a56cc5852b8ffeb00a9249ec5f7e9d7f00a1cbbb6eb0e51a500a52ce3219563141009bad859a446bc64009b7505d0cb1781200913db613f218669⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,110206,0xa16edac655e9cf200a17bc32dba9b73600a1843d6aa534d7a009d72c1d6441fc31009db3c4230c3d9be009dd8ceb13e5ac65569542c060d81ff5100978496f332c8217009904c68d606ccb300ab6a8e046e43bb500a5a973a2aff8ddf00a999949a03b7d3700a3cd3491804c9c100a78c7f9e62e18f400a18a03fc33e44b400a53534ea957029c009df04ffb658faea00a1232f6b3bcabf700992d765e8252cf900977e49a44fd8fce008d9de05eb503946⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,111165,0x9d98c8ed112021f009da6314a951418c000000000000000000099b5364044089c30099fe4d341fc61a8000000000000000000091f6bbdb5f5f5780093f9f09b95305b400a7933fce18e74d600a1d42738e56e20100a5c45fc8129313e009ff88966584e93100a3b58031305721f009daf8b1431954ab00a15c7e04e74c77c009b178835bcdba7f009d6b2397c161fcd00956c9ade58364340093d7fe6b26859860089f362da88ab6b7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨278,111243,0x99d89583a7ecf6e0000000000000000000000000000000000009715698c1895ef90000000000000000000000000000000000008f9166445f59fd700a3c19a0f426dfa1009f034ac4e1da17d00a1f90c2c0d40eda009d1851781deab01009febdb53279d3f20099e459ba8007699009d8dbbe330e0f1900973ac5539b72ad50099a985b23d0236f00917001ae58b60890091145a5913aad4300870388a13c869f5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111264,0x9ffc5dcd6909d26009b2335aba7bc4f8009f1d5cb82cae23200993a96e6a73f094009d1521e6aabdc6200970e2bf210a7f670099b994e147975b000934ef1165f1cdf40095bfbe7ad0981c8008d39d2ce4aa51ac008d12138372a4c010081b04f722948a0b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111940,0x9313c3865b4f73300931cea9b9797606009323064377f3713008f1a44b7a2c9ba9008f47f356fbff497008f61c68d30dc8020085f7be946d1f8f8008932bfa1a93341600898d56b8874447a009d1dd9dcb24197c009746ad6af38d531009b3e08e8e1e987200955ccbdcb442caf00992fddfc0a786a700932711c3ef71a7d0095d4fa40ad73f9d008f7201606dbe2ff0091babb4ad745cba0089c6cb9008ba8e500890b695c86b0a7e007f3573139c975a7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112260,0x8f3618d860a368c008f3fcedb862b0bb00000000000000000008b521f9d06ab816008b86c7a133a4a7500000000000000000008386cffeeb0de9f008598c1dcf2668ab0099394f16de2c3150093659f7d0b2881e00975c551d8762c5700917e2d16c52050000954f00d616db671008f467babcab518000930a4cca1f7486d008ba9556fe1306b5008f18384f91853c100871ccb78d99f3d800855cad10de89756007b846af2dba0566⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111665,0x8b5ff9a523c937a000000000000000000000000000000000000879f290934f5a760000000000000000000000000000000000008103514ef73128c00955325ef8b2b8d2008f835edbec9251b00937b39d1eb01817008da1107863e2c360091708e816264f6c008b6878c2a76980b008f29f59f2e074860087d5c58204682d7008b3f662302fcf8b00830f541b1d1892e00810f56f42e1d76c0071fea1b744e6cf7⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111353,0x916a8a46eb53e7e008b9e1348e9e9e92008f95ce24fa340c70089bdeb7e1cad111008d88ac3f2672cd800877d0994bab51b6008b36415bfcbc8510083cebe40dcc553200872ed189818a4e8007d3b4e7843e3a06007790e3b199061f9006b08b5ff89ac567⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112442,0x83539404b87a9350083653217abe4db900836f2bb604d244d007f1df0d3afedef1007f6cc5ae09cb6d7007f93951794e83ad00738f3d9508408d80077ded691791d02c007947506052080ed008d7e508847864db0087b2d7d05401262008ba558166d554bc0085cacc6b46a7382008989c3622fa12a1008375f7b1e3dff1b0087217c93abbd644007fac19ce947ff030081d1c8b6baf710200797b46e0abf9654006f0c81deb7a590c00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114257,0x7f4a6b2d9626f7b007f59f7fa34e6e3600000000000000000007b1637c979c256f007b63112373cd16400000000000000000006f2cb993da5eb950073edc35094562910089805559f3f4afd0083b2296fcf559a60087a0444cb3942870081c1580d880409c00857d26bea2c4b99007f6448df6949d79008316166d87fa24c007b927319d483dd5007de75181ffbbca50075874bdcb5ca7610000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115426,0x7b45651c04ea263000000000000000000000000000000000000772c6e5ae03c5490000000000000000000000000000000000006b36191f590ad8d0085759315e5e622a007fa429dde13cb47008390a76ce6d090b007dae85af33fdc7200816b7c1aa3385c5007b51732ccd1fc77007f0890012dc5971007772cbb08909ed60079db7c0ea00baf000712724216532d670000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116277,0x8163d0d190f1188007b8eebde723e15e007f7a424a096bcbc0079948692118ade2007d51effb40a68bc00773569dcc306d9e0079dac3a5e0b117000732f4e0011f711400757e810ae9ebeb5006772b71766b9dc70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 17907845835121620508858448464318844391876518758390465895607648

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
