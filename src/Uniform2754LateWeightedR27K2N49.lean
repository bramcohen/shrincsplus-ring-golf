import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,49,27⟩
def factors := Factors.ofNum 4932 8418 5500

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d508616595281ac00d508616595281ac00d508616595281ac00d708616595281ac00d708616595281ac00d708616595281ac00d908616595281ac00d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨282,65538,0xd5ca2ef7d04f4c300d5caed5b44bb65d0000000000000000000d728082118d447d00d72a9c2d1dcb00f0000000000000000000d746b14ae65865900d75a8120631ea8a00d90af3f5239976f00d503747c630933a00d9645077d67a91e00d55a719d0a893c700d9daf9ed189dd8100d5cb6f1121f188f00db3b88dc05003d600d72c3f04b368d5000db9a8c7f73f282400d766a1218f3838c00dbaf4d5a0263eed00d1726fd04e47d810000000000000000000d7d12bb2018115500d7d1ef5614536a60000000000000000000d92c5915887403e00d92eff57224dcb70000000000000000000d94a763bfefc93900d95ed1fd4f840ed00d72b481e966af4300d707923be72e63600d78f6e332d1a48e00d75fda92c18b1e800d90a1c0f58fb53100d7d274a005f3dbf00d961148f38607dd00d930adbcca7c4a400d9c84c7c2c6bcb300d96b47a083e513900d9bf708ada8521100d3438f9a4d4f93b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨366,65538,0xd726796af1bb531000000000000000000000000000000000000d7048ba781a7c76000000000000000000000000000000000000d3dc2b941db32c800db2691167e7892c00d70eb5f18ecb46700db3f9440cdc534900d723b8c9175d7c800db4cb9629d98d7e00d72769de04fb98900db3ffed30b987af00d708c5f8bdfc18600d9eb718b0791d7100d5180dd164a71c300d5a5f1697f4bcdf00cdb7ab6720a2ea3000000000000000000000000000000000000d92aee8d7794f75000000000000000000000000000000000000d90831fd873a748000000000000000000000000000000000000d5de4da3b583ff700d94e3d4dc5488a800d913034e26af4eb00d96b2122566122700d928499078c1ea200d97aaef953ea4f600d92be5a2b78d32c00d96d22085e6259900d90c8a2aa148d9000d917facff473c0100d71a4740e45d81200d3c87f450e92f1100cfaf3f5e9be1622⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨387,69295,0xd959b08604ae1f900d90d2621645eb5f00d93f38aa5a5a4b600d7e7b2c3996ade100d9119220792c92600d78aa70e00f413900d79f2c536471b1700d707c5b80c0adef00d5d47132886432d00d381acedd51c4f500d1036a0ad68466100cb40f9490ee5ea9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨343,76793,0xd5659246f933ad700d56c8dd296ef68800d57123d4cf6f4ee00d35976f9fec9c4800d37ec3886806ea300d394042b817b4b800cbf6f9c726425af00cf59b695820003900cfd11a0fb3de70400db89466b59ee30300d74b7293cc4f1ff00db4406f9d274e6200d70b14a699712da00d9e55d89171fcbd00d57443acf003eef00d939bf26d50205400d3a1809a68b494400d7210c34c74719400d10d1594f84fc0d00cf7af620dff52a500c7133a5bbaf5baf00d565ba55352847700d56cb5e0d2e402800d5714be30b63e8f00d359aa07891042200d37ef695f24d67d00d39437390bc1c9200cbf868641d51cbd00cf5a123cbfc3dfd00cfd175b6f1a24c800d9c5dedba32030500d74b9316725a5aa00d9777ee59a8b91d00d70b2f628e98c9700d91a2f82c77617f00d5746bbb2bf889000d76ecb5c41d5c7a00d3a1b3a7f2fb11f00d553ee43c51819000d10d43689731aef00cda3f34daee56fa00c7142037263bb77⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨497,82070,0xd32124df4b0b27000d3269c3e94ac4330000000000000000000d1048eddff8aab000d11ed8c45f1f9420000000000000000000c9985eb3fb700d100cbc1a2e2a3129e900d97b197a779398e00d537a0f303c5d5200d923a49e77aa6a800d3d37749b9c6dae00d794551d7687ee000d32a649880a036a00d5e20bf5a0c622100d130364a6e044fc00d3963d9b995720c00cd44c13cad8c8c000cb8b9fc080096e000c351e0cd67c98dd0000000000000000000d3214422d982f4000d326bbf8b393bb10000000000000000000d10478eefd69b3900d11ec4e14247e440000000000000000000c9940aa08b16b5800cbbf9513fea282d00d7b788a1c41047f00d537da44cfb6f0a00d753adba08b568700d3d3c35fc7b2e0700d5d873f4100f84600d32a84a3667106900d51b18fd416eed900d13023b3c331e7800d1dfb7f468f83f300cd43c2f8df5724200c9d1ad8ca2feae800c32f48180008ca3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨538,85575,0xcfaa35bc9463de5000000000000000000000000000000000000cd72669954e6170000000000000000000000000000000000000c75d86c3417f6df00d737e06ef51e46100d1f884d382f640100d5cb36c157f83de00d1691eac45df01000d52dc4ef1453a7400cfb0efd1102a57f00d3509a51b18eb7800cd9287b74a7136800cfff1bd6f9415e800c94c7a1fadfcbf900c7e01b6119a467900bf546530ea3c0d2000000000000000000000000000000000000cfa9e1d9758f1b0000000000000000000000000000000000000cd71259fc25d632000000000000000000000000000000000000c7533e94e2698db00d56aa684de9b23200d1f8cb47b1af22200d50c4ff8f47ac9700d1692bb99cf1c9300d361ddf135d212900cfb09c9b22f063700d18d09bc12ddeed00cd91471831c447b00cf2f87c04e497fc00c94731bd19ef0d000c71868259d9680c00bf2e8475a66e75b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨542,88442,0xd30c510a6367c4600cf6f5ec4f6538d600d17f144661ba6d800cdf8a97b951f59400cfe1187f5f4cf7d00cd1bb8f062e179500cdf6db0ad8317ca00c9d6581d73ebcf700cb5224adf09e11e00c5109c2cc30bc8700c32f7bc8e310b7400bb08c4a4950661a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨422,91359,0xc93cf0a4085571400c946fad58a03f6100c94d92dd176f42100c58abed320bb8ad00c5cd4147cc199ec00c5f326b8ffa10aa60bdac69897c8d43f00bffaceeaccba04100c151cae1de465d400d135007d13ba1dc00cbe6ea218dc1fcd00cfa63a30e92fba200cb408a2bbc534ac00cdf3b8121d56dc300c95210e826318f300cbde19d7c12e2e600c70599747a7b31f00c912d3f8a2ac88600c185705b7eaf9dc00bfca048efa0c1f000b76af491840ff7500c93fb8e950fcfd200c949c31ad2ab81f00c9505b226016cdf00c58fc665cbbd17800c5d248da771b2b800c5f82e4baaa297560bdc8648b6e1181e00c102250141b725c00c156886db9a081000d10c4e270d3a37400cbea78a2c44070e00cf70ef2edf4b7d900cb42ed3653d074400cdb6f18e81354b000c954d92d6ed91b200cba86684be14c4d00c7081d3dcffbf8500c7f40d1cb5e07f400c18a2de75a09c1600bf9c162c7b5975300b778559edf9a8f6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨496,93625,0xc5744570d73ed1400c57f6e3837530c40000000000000000000c1e2a5eab6a969c00c31754ba6317eb40000000000000000000bb56d075c50063300bd55e2bf724e7f100cd7bc6e2cd2371b00c928397217efdfc00cbfa8ce8df9197200c77c6623eb45dcf00cb24e75f0c22b9d00c58733915d53fdd00c9176945012051200c330aae382a517d00c55ecff0f17c04000bde4de3cf99051c00bd2a9c3831ecbeb00b3c81065115c0f90000000000000000000c5844b76f1a66e200c58f84b6f2ada6d0000000000000000000c1ff36e3edab53c00c325d0d3d67cc650000000000000000060bba16c2f4898e3400bd7573c9c17440000d12212406abefa800c93300398463f7800cf82e6703e02ab900c78a98a07002a6100cdbf6fb0a179cbf00c5975548db78cca00cbaad33ef9086e100c33f47bd5b903c300c90bf2c2fff1c0e00bf02aa057ae8b7700bfc8274397c3b6000b5017b6785fa479⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1082,94513,0xc1be5d52528d7a6000000000000000000000000000000000000bf3b5a500f794b3000000000000000000000000000000000000b91ed5bf00f1fc200c9c0a616f60230400c55c91b40bc0e4200c928ee79a40f20a00c3bcaf4d6c6ea8a00c756372d5ddaa2700c1c8a99e9303ab200c5488a3b54bcc0e00bf62eaafa45085a00c1a5befed0d902700b9ff7e65b24df0800b9645f97640cfd600afd585e4f2e4e50000000000000000000000000000000000000c1e4049fa3d39fb000000000000000000000000000000000000bf5f93feb9603b6000000000000000000000000000000000000b97ce6b353625ba00cd56acdbb9965bf00c574b176b6ee34800cbc596cab12d5b800c3dd2c091fb921000cb0561d4de9765e00c1ee981761aefa800c7f5dfa9422196500bf880370f2eccb900c5422089907440300bb2f0f2ca0670d000bd10322319a30bf00b150b001db504be⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1179,94789,0xc9906e19b69f6b200c1c3adfb9141ac700c9082ec8fe7894100c1216cdd0168d6100c72ed41d9e4af5700bf2bfe9f4ef5dba00c51e570cc6bfbd200bbd119b4fee852d00c15dc075f9093f200b743aaf2ac948cb00b91bb93d2727eec00ad6719e60c40c24⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨643,108944,0xbd09745b2bbdcdd00bd12b885870478d00bd18ce7df48e69800b92729e8bcb85af00b956d74af45ac6f00b97201c0fead54260b1639b99875599d00b36fe90932179d700b3e88dba6744c6b00c5ce46ae9d6a4ab00c123faa061cff7300c50987fb024b1a500bf42ae446e96ef500c307d70419dffd000bd1cf3ed448160f00bfb100d583b295d00b9833ece36a25ec00bbcc11a99c77aab00b51931b55a3d58a00b38ff594b7da62600a9f6f61d58a1178⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨273,107224,0xb934b3b011ccfb100b93e6020c7040980000000000000000000b5707f8c5c4924100b5a7f74a7a3aab70000000000000000000af022203035dbbb00afe41f13d5fa68c00c1fc825f211478400bd3e6858c7b36f300c128de37a7d06cc00bb663fd86a827d700bf2df031ade01c200b9451f09a842eeb00bd01fb4554621a600b5cce93f97ae4aa00b92c4020d46744e00b158cc23aa09f2800afe0ffe4a19673200a71d655bfa1cdb1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨308,106053,0xb575d96c280e89d000000000000000000000000000000000000b1e488fb36b97d4000000000000000000000000000000000000ab971bae372ab7f00bf222004653bd5c00b96aa003725d29e00bd56f06b981504400b79db8e17abfdf600bb62a4b62c4c79400b57e8e3e1bfcedb00b9346f573f119a900b30f8d69c910b2d00b56a74ae658ac4a00ad635f7f8187e5200ad14620f60ae35200a329ee4c7d9c9dd⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨406,105689,0xbb55e65f1c3211100b5a8cd5d6e19a5f00b994fe88ba6a40500b3e55240f9216a200b7a1e2e6156912000b1bdb62a905b4fb00b564ad8d798d13d00af2c45827c4bb8100b188f748cf0c83400a93f1eeeac99aa900a91886caed970d0009f0d3e747daaa3b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,106684,0xadd567eef3cabd300ade52d8f2c43a4400adef895b4044b8d00a9fd20a09e767bf00ab290623dc9516100ab41379e6d881e860a1fb38ec9bb764700a525a43e85f914900a5886d7d30b895d00b79704676220ca000b1f2dde51f196d900b5dbfb6eb0929a600b118839e06e10cc00b3e040ec2dee05f00adf69802135db2a00b18a2a48e928ef400ab5091c74545b6900ad912d14139cdac00a5c4e2b7a1a423100a52ff02d5870346009b680065fa9629b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨265,107658,0xab1033e3a4b1f5000ab18a37b259d6080000000000000000000a73820b9eddfa4200a768dc4ad5aae8c00000000000000000009f934d8800ec26000a185fb86dab2d0500b3d8744bc3a933300af1e609280617e900b3122972e59289300ad3feff26ac21a600b11408892bf62e500ab1e849b34ec20000adcd8acaf5866f500a7895733efb8dfe00ab011f4747a547700a31665b77c48a1100a1821178c83f1680097b777a7768bed4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨284,107813,0xa74629d2885ee5d000000000000000000000000000000000000a3971ec52de80430000000000000000000000000000000000009d46982417c1afe00b1127d8acbb2b6800ab4a72652e6bd4800af3eb0fd22fc46b00a971e3728b691d100ad428b13ddd286d00a74dcd90f71d82200ab10c56aac4f7e500a3c9fc9a0ad902500a7350d0a217b42d009f208c6a08ddc32009dcd656fb6a77b70093dc7c64e9514f9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,107959,0xad42a2e227de32100a7818b81ea735af00ab75d61212bba2300a5ae850b7c1b32a00a9787a73429ae0700a38132817516d4600a738c7330b54f8d009ff77a6158e9d8300a34ecf68a6345ab009b0324a58b70bca0099d9a95bb644737008f9413526d24c21⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108735,0x9f96e546ae482d3009fa3f1ed4d77524009faca74f353fe06009bb83a4daeda472009bfce56fd9ac94e009d11dba4652db4e0093b417e5aa1075d00970254c8ee920af00974d23148d0c3b000a977d2bb33c5a2e00a3bfc9f8a6b4a4600a7af1472eeb631200a1eda73cd5557c200a5aaa41d3840f09009fb26bad210526300a3574cab785038c009d1e0e5e7fa2b90009f583c6852a1f7600977c95112e401dd0095d961e7904d2c2008d22b65f1d697ca⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109123,0x9bd7b38021386a9009be5da818fb43130000000000000000000990feb080c89f5200993819f63d981af0000000000000000000915a7e79be99af300935edc37bb357b200a5a9a1cd4b2b26f009ffa60025d4eb4b00a3e77f30774ebb1009f172351e8d63e500a1e52d471394a97009bef92e18293b27009f917dd539e6e950099527418ddd8e3b009bbdf514cc4849a0093e4948a0a6805c0093396d0591d2774008971f56e88947bd⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108596,0x9912a744e1f54880000000000000000000000000000000000009554bb84e76094f0000000000000000000000000000000000008dd33d19882e51d00a1da5d6a1943edf009d1a4de424aff6400a1110b7e6c8cb22009b3955251811806009f124d5edd2e93f009918fdb85f07f60009bccb177bb2585a00957f12c1fc9410100990303ab6cd60c2008fd7697c3f2ac99008df5b714ecbb910008110133d6bcfbab⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108374,0x9f03e9d1f80c5a900993541e736638b7009d2b3f74e40c175009756f3e8965b01e009b2add86f9a2d0e00952f79f34e90ca80097e984c1d2443a40091812fc311d25040093f39789ef4a14c008b1dc0369b65e1b0085998b2a8941ad200792f827e3b3483b⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109536,0x911424eb847d00a0091222cf53ac65b800912a1ec80dd1628008be6909fd830355008d34e6d12cc446b008d55350937ffcf700816bed96e0c92f70085b27b3851af42f008728e5880933c82009b18362541713d200954be539366dc1f00993d4d2b29a44c70093682fc1693f6e9009731aa9b9c55ef500912f88966a224f10093d15cb62cf2782008d699dc30c44e82008f8930053e5d408008757fd1ac3dece5007d289376f9a420700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111405,0x8d111af7db55323008d1da378c55caf0000000000000000000087e217975cc359600893174950b8b5cb00000000000000000007d1220458fcbfe30081c00608ce0c4a700971f1fe4af8af0c009151a5732fff31700953f3503dbe2e29008f670d858dd4c7e00932cea2f8a9d593008d25f4b3e404e8c008fc5f11a526b82d0089592cc13cb0ec9008b9fd44559f101e008362eede2d9b6c30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112613,0x8910cc79a233b6700000000000000000000000000000000000085070174ee0b74c000000000000000000000000000000000000791aab943a618cc00931bdaffcf58b8a008d4c4313bbe5a250091384829261101f008b5d8f63ed8c2ff008f236e40d89d96200891aa2bd54f8614008bb5e5ef8c9f2eb0085426548bad1065008798c984b87e866007f0bcd0ae2697540000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113508,0x8f128958c1c5a39008940429fdafb741008d2b2b71339559300874d2c1ce425a65008b129e7562e960d0085067e1dc05a04d00878d6056cedd22b00810ad1c569e1a9c00834a5c2331fbcb7007551ecff578b1ad0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2479126099535311119420971264310448081900715658252361818534055579

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
