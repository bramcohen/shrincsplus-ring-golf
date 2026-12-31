import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K1N19

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,19,32⟩
def factors := Factors.ofNum 6013 12181 6745

private def p32 : Recipe := ⟨0,65537,0xd1de344631593e600d17e9038277a98500d3de344631593e600d37e9038277a98500d5de344631593e600d57e9038277a98500d7de344631593e600d77e9038277a98500d9de344631593e600d97e9038277a98500dbde344631593e600d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨1215,65538,0xd906b72408ad93600d9078fbd42f500400d9081dfeba7167a00d91e58f7c6d845300d9251c110ed4e0e00d928f66c4f5d17d00d7217daa3b4889d00d78e9688a75100b00d7c9ccf57aad0a700db60de611a0b6c000d7541761cf96ec400dbc2b1e46ca748000d7b0698f6599ee600dd17e4109c7e01900d9087ee9b458c8a00dd4a2acd7c5c3e000d92b68545b90d6800dd54f6723257e4c00d7ee0a0a8d84ae600db969dfaef30d1200cf201c33603fc4600d907d57e326ee1d00d908ae176cb64eb00d9093c58e432b6100d91fbcfa77c71ec00d9268013bfc3ba700d92a5a6f004bf1700d724989130c01c900d791b16f9cc893700d7cce7dc70249d400db1ec55d0d7400e00d7555798c01cb3a00db6ea31acfb01f900d7b21d1a58f70c500dbc7f68434590dc00d9099d43de1a17100dd0d4c6fe73cf0600d92ccc570c7fb0200dd14b385c51ff8f00d7f124f182fc41100db2ffc28ceacd9300cf4a489e95f3f75⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨1263,65538,0xd7d7b4829e07c8e00d7dae775d3c261f0000000000000000000d75b5334054310200d7690f09721ebd00000000000000000000d1ff6fe1d5a76ab00d3bf69a0525483e00dd200cef3eee41000d903d8ed13a951800dd23f23c7f406cd00d9045ae6b7e95ee00dd169b2a995765500d7dd17381b47e4c00dbdd659f12cc1f400d771e5c7b0d699200db3240962f7ed0f00d526add9d9fbc6c00d3316f1319527c300c9af3f991ec589a0000000000000000000d7dc840b1c630e900d7dfba4debaa39c0000000000000000000d75fc22cdb77a7400d76d8c47994b2de0000000000000000000d30b7ab598e3e7700d3cc213ce851aa800dbdaca6e056df2700d90609c4c2a12c700dbe2545ad4c015100d906b7f77300d3400dbcd70719a52e7400d7e1ec51a9fce2100db8cbdb23800c0f00d7766c141b7875700d9fcfcaa2950b1400d52d549474dd16800d1e1372ee8129ba00c99c111e8e6f07b⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨490,72870,0xd5ecf223e4023d5000000000000000000000000000000000000d5139d43494ea95000000000000000000000000000000000000cf3dac16159d62800dbcaa1d9696bc0200d78a515b87bd2ce00db8eb035efdf43500d74fd7e956dba7100db3c121b9a5ef7400d5f14c0d665530100d9ae235f500fcd400d521610fdbe994700d790921eb8c60a200d12314a8f026e9400cf0175b1b843d6c00c52708151487bed000000000000000000000000000000000000d5f5f8e7cd2cdd2000000000000000000000000000000000000d519e2f70e465ba000000000000000000000000000000000000cf4cef753e0a67a00db7d95b456b415b00d79023ac346042000db4d002496519a500d7553cee87bcdfc00db08f3bb1e91fec00d5fa5d2d32ed42600d96a90d41d4bcc800d527c8c1c46f49c00d75301272d9539400d12c5c3fed3ba1600cda23b691c2806600c52cb60760b4db4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨824,80496,0xd98ef877b7e7ddd00d592f465b1e6d6600d9390479949209400d5326ad23cb015700d7b4d9a34043b0500d38565b87f2a9ac00d5fc11581ae420000d1705a25ba3380b00d3757a5e2c88c0900cbc14f8db7122bb00c94c506f4b49a8d00bfa7d3237946d76⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨860,86530,0xcfcbdb4bc0daf0900cfd9a2c7d5199d400cfe2af8819a54b400cd25da26c63a7f300cd59f07ed9f15e300cd779e390bc417500c369ebc8f01025400c757e5a64e35b3a00c7e2fc0150adb7c00d783bd1356d9a3000d3385787d82142000d717b467deb730600d1b3432555a284b00d55f1027e75636b00cfe8d9eb2a3163c00d3620747f20b23e00cd8a7377d8d798e00cf9d6e31fd610ec00c91c0db20dc093100c548d35ba59860d00bbe8107b337e9f400cfcd7b26313aacf00cfdb42a2457959a00cfe44f628a0507a00cd2778a28adb07100cd5b8efa9e91e6200cd793cb4d0649f324c37e80937981c4600c75b24c28d16a1900c7e63b1d8f8ea5a00d746794f1cb441500d3392f72c2069c800d5d9e050de142ed00d1b484d435de80e00d52afe1d488631900cfea79c59a9120300d330c017af68da500cd8c11f39d7820d00cf6d625623927bc00c91dad402d310a000c51c5e7d165fd8b00bbee6f7c40a2408⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨897,91126,0xcd08e0195bb83f900cd10d21e467d4820000000000000000000c94c6147807af6300c986af349ce3bd90000000000000000000bff13f7839044e000c386559966aee2800d3ff1a3fde6b11c00cf933c415303c0d00d35d832d9eb1ed600cf097d9fe05ae0f00d19d4878827f74f00cd16596b82abef900cf8dc0d7e91254b00c9ad97590c9b21500cbe2f15be17b8a700c5320ba718a698800c175c4adf537cbc00b9060fff3925ae80000000000000000000cd0adeb9479a02a00cd12d58d1e57daf0000000000000000000c94ff2895fc1a1200c98a61b13216c610000000000000000000c107941a605c1c600c38d9cb17f819df00d3afec0fc9719cd00cf95a1560f0392500d32945b8c46e65100cf0b2f42f7120f200d1613c45fff001100cd186020f8ed36f00cf56f58e5167ab800c9b15eebaf828e700cba71934f4066a000c535fd8920ef9a000c1424b5a8381fb000b90af457dd61236⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨951,93770,0xc92bb948104083b000000000000000000000000000000000000c58a4e4a2e73f77000000000000000000000000000000000000bd794805c62be5500d12f6c77126cb1200cbd929cccc73f8900cf93724720d311500cb2e9db3081a6fd00cdcf2ef7c52ca8500c9330d96f33493e00cbb291be8f79c3a00c5c5131be5a839500c901c2187a7292100c1001c585d3370800bd85fa07b0fad4100b3b530d61a30b93000000000000000000000000000000000000c92f58dfe322b79000000000000000000000000000000000000c590b12979bf347000000000000000000000000000000000000bd910f5dec3f6fe00d100f0378147a8c00cbddc70611f283300cf57dbfa4381fe800cb31ca1dc0518eb00cd8c8f63f0ec13800c936b723392d8d600cb77079d7820a8100c5cbbc4c7084b0000c7c31a9b81d570b00c106a5c7a5941e800bd51f8972a1f2f400b3c37efb8b7c716⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1031,95444,0xcd209d2db17228a00c90b390ea24c62f00cb7ae7885ea088400c74eddbc097844e00c9a936ba4ed1a3e00c5483076464bb3600c77fe47c545d48f00c1b8ffbf188d99400c39c973e6aaeaba00bb27f0de5ae4bf800b92283202f0ad3500adf86617cda7ea4⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨833,97358,0xc1285561e0fbd4500c133f264cb6033200c13b92fb89edc8600bd22a476dc446bf00bd61009fdb02bc700bd8488c8fb6a66524b3291fe95ecfdcc00b5dc4858db67d7700b749c07ca4c408d00c971ca70eec285f00c51bd1b43ae7a2300c7d6659041a345e00c358df107cbe98500c5f8091f8d11aa400c140c544adbf2a900c3a331a0ee5861300bd9b14e1e8ffb1e00bf6c5484968917c00b781d17f7247ffc00b3f87c563a666cc00ab40de6ebe7446400c12c02410c40bae00c1379f43f6a519b00c13f3fdab532aef00bd28810fe744dab00bd66dd38e6032b300bd8a6562066ad5024b3573bed31e337100b5eab9add53a0dd00b750f92721ad24000cbe95e2f43775c900c51e689943a196200cb3740cbe7ae6ce00c35c3be6e08c23000c94d82e96473c4600c1447223d90411100c7155f82a03572b00bda0f17af40020a00c1e2243916569c600b7890a29ef311af00b74dcf257e3c6de00ab4db09fbcde0ef⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨893,99170,0xbd1fccdc5224bd000bd2b1551edc71e50000000000000000000b91d36f2e2f39b900b95e1d48ef59d910000000000000000000af93f1ea94c395a00b315db48624bd1d00c5743d2d5fcd66e00c11b76063166cf800c3d0c0a0232de0000bf51b19fac093cd00c1e8a4e2ff7690800bd32f6ff894b31100bf961fbc889f6f300b9899535ecb863400bb8a518ef062bba00b3aa1c461bf19e500b1143334d877f1200a7657393f05563a0000000000000000000bd2781349abe43100bd32df6c27c792c0000000000000000000b9293df152def7c00b96a9c951b1466c0000000000000000024b117808c19fe48500b32a2fc096953da00c7ec9b95b3f00a000c12123d324d6e0f00c73384b4f5c706c00bf59086a727282c00c54353ba43510fb00bd3acfec871892800c30cb997dbd69e900b99660d93b9fe2200bf04e9df388714700b3bfcd3bc7fd4dc00b36d8363c7177a300a7a096e954185b7⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1074,100020,0xb91e686f58d26c4000000000000000000000000000000000000b53a8d552b61724000000000000000000000000000000000000ad2d09f30dde86300c16b2bf65bdc89200bd138af0b899e4f00bfc225c6da0bd2000bb46185e8ec2a2e00bdd76940e19321d00b9276ca0240c72f00bb8ad0ae68cdd8000b577a814ff39a7300b7930dc2532d59300af711d6a941faa500ad1db92b59e7f2800a336220d38a4003000000000000000000000000000000000000b92aff93097557c000000000000000000000000000000000000b54f007d0706185000000000000000000000000000000000000ad9825a91035f8600c3e09bc59dc0f1a00bd1cbfda0e75e7d00c329dac7079efa600bb5201f88d79ae200c137eca0f2423ec00b9342b7b66fe04f00bf053dfca750d4000b58d0e3f86aae4700bb0ab186a8d16da00af992d4ab21c6ed00af7a1db3e6927b400a382474ba002d91⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1440,100361,0xbfcfa9d69076aaf00b916c6fcc2a4e1b00bf1e4db670b685400b74a3cf084bdea100bd2a0dda170bfc300b52b496edc4d89200b9eb49b0b47ab7e00b16e781ec77d7f900b5dcc9675d5a12f00ab29b61bfb28d2400ab445fe61637bdf009f1c3a251b41d72⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨785,134144,0xb365366a939b80000b375f7186e4901900b380f7c6f74e2e300af024d76be7960000af3a2446e48a22b00af59f544329d66f24a3a3f245004e6c700a75852a2be340bd00a7df9d033360eea00bf54a73720d169500b9579da41300ce600bd3a7474aae759300b72ccfef1b3da9900b9e09e3bc944ca900b38876c37e0ac2400b71f7d12252d1ed00af6e25c8ded8fd300b1819ea9e6b84d900a91934c50941e1200a596ff5cf1c46c5009b49735a2d09847⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨203,129229,0xaf428751406a98a00af512e17910dcca0000000000000000000a9f4b46dc52c0ff00ab344f3d38926f80000000000000000024a10c62b2fcf025400a384c57e19baf8c00bb141a8028ada4a00b51617417a16ee900b9086427814859e00b1fa261e774568b00b5a6fa9e48f977200af5b714b35e88cc00b30ed9a63a7ee2f00ab5b222ae90650500ada29825f399db300a52f298a976559500a19c8dcf55c167700975ce8836ed447f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨253,126266,0xab363ac046c788e000000000000000000000000000000000000a70ffd011bbc14f0000000000000000000000000000000000009d7f81fc7745cf200b5db567f5d8366000afe166a89f7849e00b3d2b6abff9d34d00adc28d9b32097da00b181fcd18111bd900ab41218f0f444cd00af0156eed91490a00a74655b473c11bc00a9a5e7c580d3bd7009ff8491d934a5ca009da107bf773f20e009321b36ca68f159⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨297,124639,0xb1af9fdbb1f35b900abb4fee597ec24100afad1f16fadd9d100a99e4edde6a5dcf00ad66e4829e885a700a72986252f20b5900a9dbee92acfa06800a31c0ba9080541500a5708fff52c63f3009b11a01fe3ac38400995c16be59589c3008d335f41ebbe6f3⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨205,124938,0xa1e862e9dacae5d00a1fd715a4d914d400a305a2d1ccf21e2009d6746a3ce3dd34009db79b884968545009de56120a792a612491f4111a3038fef0095ae6584d9613cc00972be6a7070a95b00ad91babcf4e019600a79373910af13a500ab8cc5e3640cfbf00a57aa35b88fa3b500a94593e85ccbec800a30a58ce63fd39400a59b10b616deb03009f013658bdac8e500a10d3336f5f6cb100975fbd601b9ebb00093e58d6cd1db76300898ee3d3812d75e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨161,125671,0x9dc149d4c30e22d009dd49d7620a024f00000000000000000009951e374d0e1fa10099a4476fa30d62a00000000000000000248f53ff1645cf8b60091eb2c0b931cdfe00a96fcd7218048d400a36ea5d31f384ea00a76987fd72fc25c00a156b8a35584b6600a528a0b7660c83b009de22286457d59700a17ea5f955c0c020099db8153006ca36009d1b8074ce531b800937db88e1a3875100910dfb4468b63fd0085b555a112dae50⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨211,125747,0x99ad95ee89f79b00000000000000000000000000000000000009568d855cf393680000000000000000000000000000000000008bed85d041af99a00a550c4f67d9cf04009f4e57d9dacb9be00a34b60ab8ecab01009d3956628ff79ff00a11195f7f72d5420099bc576fa27b001009d6711b6c3e818b0095b52fcdae945dd00991a736ca038089008f40971a235f888008d1377d356798640081712c582ba2d89⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨250,125761,0xa137b8711c9a5a5009b33ead9d3eb13f009f32a3098928ff40099207a739a571e7009bf960db98ab8aa009596c2d9f099c1c0099475b2a0da302600917685e0da98ea10093eb7798358cb800089629ee894587460087d019b4c946555007b9207db84c2290⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨150,126773,0x9149a3da2ef4f3d00915808a1f2ed0080091617cb0e1a1d4d008bda8cf9c86d980008d223c373707c15008d4069395a47a6f24814d94d4a4636160085193f00583348a008587057e577a086009d21688d2c6e31200971b34ac9dc4055009b19673c65b18720095056108ffe342f0097c540e7ec39c44009167ed75e1acb25009517d21c0e8008f008d538f3cc16f078008f67a58b3399cdb0085ca3473dee8ccd008349ef6f277265b00790ac194f648d85⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨112,127617,0x8d2db561fcba5fb008d3ad28c4c1df32000000000000000000087bf1d09d3e9cdf008915e84c02fa54600000000000000000247dca7b7a59bfd9e0081432c60edda00c0099064c62c14f4a40091fe0b23121d04e0095fb992fbd3fa41008fd50b109b4d2370093996c25c16ddff008d43ff78fd3247b00910391955ef4d0e00893a565a51d2893008b7b387d5da15f40081f40c38d34a807007f71dfd1eb1cf0d0075261ebca9ea7c6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨166,127518,0x892004527eed32900000000000000000000000000000000000083de87cdf1373dd0000000000000000000000000000000000007b4ddba932598090093dbcb9aa16adf8008dcd852c8213c9c0091cdacbc307dbb0008baa6e262e543ce008f77bc8ff9ee43e008929facc7e40035008be686cac25842b008521a8c89a0159b00877aac27349593f007da7b63022daad6007b7a06ed332eac7006ff37cabfaa9b8a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,127305,0x8fb56f9ae7f8e030089a6f2c3393fe62008da925ee119ee5d0087878061befbe36008b5a376189cff8d008510cdf1f7757d80087bbcb3d1aa9e0e007ff23649b5eeddd00834aeac3c696de20077e00b71f65fc4a007737927542401a0006b15109afdafa63⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,127918,0x7fc1a62b30d40d9007fd4220047e613f007fe077c9c3e28b3007b4c004e829a531007b8ff393814e5b2007bb65d7b44fb46c00711555ca8a959eb00739f400014577b2007514e94c034f449008b92d39560945d1008584b0b8de93c710089844a99d44e0fd008363a805b91008e008736c8da767fa59007fe8a2f93feaaf400837e74661988bb4007bce819ce723431007df296ba6b6487f007540db188bb56ca0071bf6e0c91af58300677640144849a19⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,128200,0x7b993e2b6b8e6be007baa74a88bc0c54000000000000000000077347678163fe6600777c16103d2d02800000000000000000006d03133d33636f9006fb87b8e5c8b9c80087679af24f4cd1e00815a1a098eb7c9600855a2fa64e96f26007f3cc6f86359d41008316aa66eefaf95007bb658fcefdc5eb007f615e3a0b7999f0077ab45ced3579b6007b03ece64e1e7030071525d3508d79b7006d1e5c064847963005b89426401bb702⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,127766,0x777f16cf44bd4f6000000000000000000000000000000000000733c2198f73c04500000000000000000000000000000000000069059186553dfa200833f8871aedcb17007d3393d90c24cbe00813501e56325336007b1b4bcc0605ff6007df63baae2008b400778c11ef42d5b48007b4448a9ae877f100737f279e15426640075f2630d7b6a551006d01cf059dc79ff00617f5b7d40c0a750051ae49d8936c344⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,127468,0x7f1e08a0350a9890079139bd28d694d4007d1502c4be7b8940075fc1bd3d6d310f0079c11a0febe895b00735ffb976a34d3100771c200cf43d802006f36f2ded9daec5007191b1399f86d44006530408cd20cf160055f5caae318715f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,128542,0x6f03e8fb8c72f67006f142f2835ae590006f1d660efde68e10069345950088216a00699e4b18bb811db0069d273a8cd57d65005b77f25829f54ef005fcbb9ee0b20bce00613aad30300e9a90079fbb0f95ddec8e0073e7635080606de0077e4e7c521b7a230071b8c2ce30089d000757bca9d7e893af006f23ad5dbe4ce8d0071bc5cf3548214f0069f3672a4fd48e8006bd93290abc60a100616cd150bf3de1b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,130313,0x69ae8e57cdcbaab0069c87a3e593ef57000000000000000000063dc4d40694b83400654f14cfa4efaf60000000000000000000571b2dd0658cdfe005bda0e2dcc65b460075b12259176ba02006f9d4e5a4c9fd4d0073979c42603b550006d6f9bccde1e2b4007139954baf243c20069d99fa3feb72d6006d6c9dac1de252800658abfc42bd1f5f0067a9d50ec030416005d783044e6a903d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,131624,0x6569b83b74c32040000000000000000000000000000000000005fb521befd6b09e0000000000000000000000000000000000005324015b33b5878007166f1239456b95006b54fce705cd9dd006f4e56ecb2ee04100692bf17b0a45f46006bfc7d21b4552ce00657bad2fc8dc8870069260a2925917d400612d5c3c98986ea0063701726951759600591b5c7559b177e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,132750,0x6d23042595908ff00671368a458b38dd006b0c62da28d9fcc0063ded8a6c915c96006791abf5614d104006126f8fdffd621d0063c2ac5c41339b5005b94fb40abd555a005f1151d405ce6e6004f5d15ebd7a2b6f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling10 : ℕ := 1147203286600277312273147573546695633514326767594652041216
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 1425728821121685012319647279111573388276060761513293097652
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 1741672897493952651393568961051284613939487483898944035491
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 2097015335328538382467369894505707336928967166432507588084
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 2493756626259456215993303711160881638780330886717893982777
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 2933917903696635263403707259178066706599013883733943119648
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 3419541056376320600641066741905377734279943658231464839110
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 3952688982947767314625528469506296056320637462742993891792
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 4535445984876898330717977297886555937746324106339767723996
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 5169918295002412698628069015265326642248881383001426647403
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

#print axioms bound10
end Fast.ShareR32K1N19
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
